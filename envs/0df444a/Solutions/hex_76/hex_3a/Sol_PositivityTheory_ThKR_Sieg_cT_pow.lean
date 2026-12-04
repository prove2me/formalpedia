-- Prove2me | solution 1 for PositivityTheory.ThKR.Sieg.cT_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:26.699159+00:00
-- url     : https://prove2.me/submissions/2ccba5ee-6f05-408f-9c78-880ab3851ec9

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
namespace PositivityTheory.ThKR.Sieg
theorem _root_.solution (P : Matrix (Fin k) (Fin k) R) (m : ℕ) : cT s (P ^ m) = cT s P ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, _root_.Formalism.UG.cT_one]
  | succ m ih => rw [pow_succ, _root_.Formalism.UG.cT_mul, ih, pow_succ']
end PositivityTheory.ThKR.Sieg
