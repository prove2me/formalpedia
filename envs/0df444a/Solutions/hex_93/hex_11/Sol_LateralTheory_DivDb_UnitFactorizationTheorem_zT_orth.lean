-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.zT_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:36.03613+00:00
-- url     : https://prove2.me/submissions/881c0c8c-bbce-440b-bd58-36341d9b0d27

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_e7.hex_5d.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_p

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
variable {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) {T T' : Finset (Fin n)} (hd : Disjoint T T') : zT p T * zT p T' = 0 := by
  conv_lhs => rw [show zT p T' = ∑ j ∈ T', p j from rfl, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj => by rw [zT_p hp, if_neg (Finset.disjoint_right.mp hd hj)]
end LateralTheory.DivDb.UnitFactorizationTheorem
