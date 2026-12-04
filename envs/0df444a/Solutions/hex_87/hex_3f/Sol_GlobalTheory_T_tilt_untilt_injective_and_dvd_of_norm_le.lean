-- Prove2me | solution 1 for GlobalTheory.T.tilt_untilt_injective_and_dvd_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:52.243577+00:00
-- url     : https://prove2.me/submissions/7e0695f4-e3b2-46e4-a371-35f7e44091fe

import Mathlib
import Definitions.hex_dc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltInjectiveAndDvdOfNormLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltInjectiveAndDvdOfNormLeStatement
import Theorems.hex_32.hex_2b.Thm_GlobalTheory_PSer_untilt_injective_zero_and_dvd_of_norm_sh_le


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], (∀ x : Fl l, sh x = 0 → x = 0) ∧ ∀ x y : Fl l, ‖sh x‖ ≤ ‖sh y‖ → y ∣ x := by
  first | exact @GlobalTheory.PSer.untilt_injective_zero_and_dvd_of_norm_sh_le | exact GlobalTheory.PSer.untilt_injective_zero_and_dvd_of_norm_sh_le | (intros; apply GlobalTheory.PSer.untilt_injective_zero_and_dvd_of_norm_sh_le <;> assumption)
end _root_.GlobalTheory.T
