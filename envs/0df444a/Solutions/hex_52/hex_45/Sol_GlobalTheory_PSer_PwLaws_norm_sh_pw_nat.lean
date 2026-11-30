-- Prove2me | solution 1 for GlobalTheory.PSer.PwLaws.norm_sh_pw_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:52.845702+00:00
-- url     : https://prove2.me/submissions/f80e472f-9ef7-4a43-b9c3-e88f8fc13186

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLaws
import Theorems.hex_6e.hex_b5.Thm_GlobalTheory_PSer_PwLaws_pw_nat
import Theorems.hex_19.hex_4e.Thm_P2M_GlobalTheory_PSer_PwLaws_sh_pow__e1b20480321c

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
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.PwLaws
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PSer.PwLaws
theorem _root_.solution (n : ℕ) (x : Fl l) : ‖sh (pw (n : ℤ) x)‖ = ‖sh x‖ ^ (l ^ n) := by
  rw [pw_nat, sh_pow', norm_pow]
end GlobalTheory.PSer.PwLaws
