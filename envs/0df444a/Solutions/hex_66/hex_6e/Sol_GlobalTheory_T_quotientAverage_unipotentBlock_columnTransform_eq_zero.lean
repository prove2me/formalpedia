-- Prove2me | solution 1 for GlobalTheory.T.quotientAverage_unipotentBlock_columnTransform_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:06.662461+00:00
-- url     : https://prove2.me/submissions/86b7d8b6-cc00-43f6-a580-4918866bd111

import Mathlib
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZe
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_17.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZeStatement
import Theorems.hex_e6.hex_ea.Thm_GlobalTheory_CuspGeneric_avg_colT_blk_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ) (f : GA E a → ℂ), m + 1 < a → Good ψ (m + 1) f → ∀ r, 0 < r → r ≤ m → ∀ g : GA E a, avg (ratV E (UnipotentBlockColumnIndex a r m)) (fun n => colT ψ (m + 1) f (blkU n * g)) = 0 := by
  first | exact @GlobalTheory.CuspGeneric.avg_colT_blk_eq_zero | exact GlobalTheory.CuspGeneric.avg_colT_blk_eq_zero | (intros; apply GlobalTheory.CuspGeneric.avg_colT_blk_eq_zero <;> assumption)
end _root_.GlobalTheory.T
