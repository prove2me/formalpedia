-- Prove2me | solution 2 for GlobalTheory.T.norm_sh_le_sh_int_sum_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:33.510559+00:00
-- url     : https://prove2.me/submissions/f6ea5b0e-8c5e-49f6-b0ea-8c69855096c8

import Mathlib
import Definitions.hex_b4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltOrthOfUntiltOrth
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltOrthOfUntiltOrthStatement
import Theorems.hex_ff.hex_9a.Thm_GlobalTheory_tilt_orth_of_untilt_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (m : Fin h → Fl l), (∀ i j, ‖sh (m i)‖ < l * ‖sh (m j)‖) →
    (∀ (c : Fin h → ℚ_[l]) (j : Fin h), ‖c j‖ * ‖sh (m j)‖ ≤ ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * sh (m i)‖) →
    ∀ (c : Fin h → ℤ) (j : Fin h), ¬ (l : ℤ) ∣ c j → ‖sh (m j)‖ ≤ ‖sh (∑ i, (c i : Fl l) * m i)‖ := by
  first | exact @GlobalTheory.tilt_orth_of_untilt_orth | exact GlobalTheory.tilt_orth_of_untilt_orth | (intros; apply GlobalTheory.tilt_orth_of_untilt_orth <;> assumption)
end _root_.GlobalTheory.T
