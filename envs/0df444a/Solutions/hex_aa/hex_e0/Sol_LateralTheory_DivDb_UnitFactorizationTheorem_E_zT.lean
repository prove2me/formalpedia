-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.E_zT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:19:58.425134+00:00
-- url     : https://prove2.me/submissions/e79548f4-245a-4943-8e92-ebb4e12f044d

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_20.hex_1d.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_p_zT
import Theorems.hex_10.hex_e7.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (T : Finset (Fin n)) (i j : Fin n) :
    E i j * zT p T = if j ∈ T then E i j else 0 := by
  have h : E i j * p j = E i j := by rw [E_p hp hE, if_pos rfl]
  conv_lhs => rw [← h]
  rw [mul_assoc, p_zT hp]
  split_ifs <;> simp [h]
end LateralTheory.DivDb.UnitFactorizationTheorem
