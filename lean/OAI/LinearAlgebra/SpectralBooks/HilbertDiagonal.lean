import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw

/-!
# The price of a shared bit in a Hilbert space

A finite set of sites spans a finite-dimensional real inner product space. Its normalized
mean width can therefore be evaluated using an ordinary finite-dimensional Gaussian.
-/

namespace OAI.LinearAlgebra.SpectralBooks

noncomputable section

open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normalized mean width of a finite support, evaluated in orthonormal coordinates
on its linear span. -/
def meanWidthInSpan (S : Finset H) (hS : S.Nonempty) : ℝ :=
  let V := Submodule.span ℝ (S : Set H)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let coordinates (x : S) := (stdOrthonormalBasis ℝ V).repr
    (⟨x.val, Submodule.subset_span x.property⟩ : V)
  meanWidth (S.attach.image coordinates) (hS.attach.image coordinates)

/-- The shared-bit law of Theorem 5.3 on a Hilbert flat. This includes singleton supports
and finite supports in infinite-dimensional Hilbert spaces. -/
theorem SpectralPlacementPrices.diagonal_eq_meanWidthInSpan
    {F X : Type*} [Field F] [MetricSpace X] (P : SpectralPlacementPrices F X)
    (e : H → X) (he : Isometry e) (S : Finset H) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidthInSpan S hS := by
  classical
  let V := Submodule.span ℝ (S : Set H)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let b := (stdOrthonormalBasis ℝ V).repr
  let coordinates (x : S) : E := b (⟨x.val, Submodule.subset_span x.property⟩ : V)
  let sites := S.attach.image coordinates
  have hsites : sites.Nonempty := hS.attach.image coordinates
  let chart (y : E) := e ((b.symm y : V) : H)
  have hchart : Isometry chart := fun x y ↦
    (he (b.symm x : V) (b.symm y : V)).trans (b.symm.isometry x y)
  have himage : sites.image chart = S.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨a.val, a.property, by simp [chart, coordinates]⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      let z : S := ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨coordinates z,
        Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩,
        by simp [chart, coordinates, z]⟩
  let Q := P.pullback chart hchart
  let hE := innerProductSpace_catZero E
  have hjoint : Q.JointlyConvexDiagonal hE :=
    Q.jointlyConvexDiagonal_of_raw hE (SiteTensor.rawDiagonalJointConvexity F)
  change P.diagonal (S.image e) = meanWidth sites hsites
  rw [← himage, ← P.diagonal_pullback chart hchart]
  simpa using Q.flatDiagonalLaw_isometry hE hjoint isometry_id sites hsites

end

end OAI.LinearAlgebra.SpectralBooks
