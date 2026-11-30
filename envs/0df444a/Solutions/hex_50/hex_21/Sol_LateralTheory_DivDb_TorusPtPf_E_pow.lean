-- Prove2me | solution 1 for LateralTheory.DivDb.TorusPtPf.E_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:53:03.28277+00:00
-- url     : https://prove2.me/submissions/8983cb8d-4af6-47c4-96ef-e58f75007a40

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
import Theorems.hex_28.hex_5a.Thm_LateralTheory_DivDb_TorusPtPf_E_add
import Theorems.hex_02.hex_3b.Thm_LateralTheory_DivDb_TorusPtPf_E_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]
namespace LateralTheory.DivDb.TorusPtPf
theorem _root_.solution (a : C) (m : ℕ) : E a ^ m = E ((m : C) * a) := by
  induction m with
  | zero => simp [E_zero]
  | succ m ih => rw [pow_succ, ih, E_add]; congr 1; push_cast; ring
end LateralTheory.DivDb.TorusPtPf
