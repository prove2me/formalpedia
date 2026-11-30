-- Prove2me | solution 1 for GlobalTheory.KumDlog.int_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:28.471803+00:00
-- url     : https://prove2.me/submissions/893a245d-b940-4bf2-8972-aba93568000d

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Theorems.hex_69.hex_51.Thm_GlobalTheory_KumDlog_int_alg
import Theorems.hex_ea.hex_7f.Thm_GlobalTheory_KumDlog_int_of_pow
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KumDlog_ppow_pos
import Theorems.hex_43.hex_f4.Thm_GlobalTheory_KumDlog_kummerTower_qq_pow_level_eq_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution (T : Tower p Ω) (n : ℕ) : IsInt p (T.qq n) :=
  int_of_pow (ppow_pos n) (by rw [kummerTower_qq_pow_level_eq_q]; exact int_alg _)
end GlobalTheory.KumDlog
