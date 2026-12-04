-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_etale_units_divisible_degree_kernel_of_smoothProperCurve
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-12-03T12:38:40.497214+00:00
-- url     : https://prove2.me/submissions/e247501d-8216-4559-8630-a7b0d9e3e91f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Theorems.hex_3c.hex_68.Thm_AlgebraicGeometry_Scheme_hasJacobianPointModel_of_smoothProperCurve

noncomputable section

section



end

section
open PhilipponKummerSequence (units)

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r] (hdim : topologicalKrullDim X = 1)
    (p : ℕ) (hp : p.Prime) (hinv : (p : K) ≠ 0) :
    ∃ degree : (units X).H 1 →+ ℤ,
      Function.Surjective degree ∧ ∀ x, degree x = 0 → ∃ y, p • y = x := by
  exact PhilipponJacobianPicardReduction.exists_divisible_degree_kernel r
    (AlgebraicGeometry.Scheme.hasJacobianPointModel_of_smoothProperCurve K r hdim) p hinv
end

