-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialH_query_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:53:53.421244+00:00
-- url     : https://prove2.me/submissions/c8021639-36fa-4e74-b8ac-7164a32a93af

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    {t : ℕ} (ht : t < T)
    (hstep : (data.xi t = 1 ∨ data.xi t = -1) ∧
      data.xi t * data.queries t (data.sigma t) =
        |data.queries t (data.sigma t)| ∧
      ResistingMaximumAt data t ∧
      (∀ x, data.partialH t x =
        max (data.partialG t x / 2) (lpNorm p x - 3 / 2))) :
    -(t : ℝ) * data.delta / 2 ≤ data.partialH t (data.queries t) := by
  have hpiece := hstep.2.2.1 (data.queries t) |>.1 t le_rfl
  have habs : 0 ≤ |data.queries t (data.sigma t)| := abs_nonneg _
  rw [hstep.2.1] at hpiece
  rw [hstep.2.2.2]
  have hmax := le_max_left (data.partialG t (data.queries t) / 2)
    (lpNorm p (data.queries t) - 3 / 2)
  linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
