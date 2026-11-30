-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.sqrt_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:02.072588+00:00
-- url     : https://prove2.me/submissions/54f723c0-6a4f-4fb1-a135-21c2e2a4b516

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
open scoped MatrixOrder
open ComplexOrder
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    ∃ B : GL (Fin N) ℂ, A = (B : Matrix (Fin N) (Fin N) ℂ)ᴴ * B := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hdet : IsUnit B.det := by
    have h1 : IsUnit (star B * B).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB ▸ hA.isUnit)
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  refine ⟨hu.unit, ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using hB
end PositivityTheory.KB.BlockInvariants
