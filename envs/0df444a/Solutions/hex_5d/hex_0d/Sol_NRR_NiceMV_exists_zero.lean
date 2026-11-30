-- Prove2me | solution 1 for NRR.NiceMV.exists_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:49.044409+00:00
-- url     : https://prove2.me/submissions/2a7a0374-1f08-4812-9f47-d32b3fed4c08

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_67.hex_49.Thm_NRR_NiceMV_continuous_eval_fiber
import Theorems.hex_6a.hex_05.Thm_NRR_NiceMV_eval_left_neg
import Theorems.hex_4d.hex_cf.Thm_NRR_NiceMV_eval_right_pos


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    ∃ y : SignedInterval, φ.Zero x y := by
  have hmem : (0 : ℝ) ∈
      Set.Icc (φ.eval x SignedInterval.left) (φ.eval x SignedInterval.right) :=
    ⟨le_of_lt (φ.eval_left_neg x), le_of_lt (φ.eval_right_pos x)⟩
  obtain ⟨y, hy⟩ :=
    intermediate_value_univ SignedInterval.left SignedInterval.right
      (φ.continuous_eval_fiber x) hmem
  exact ⟨y, hy⟩
end NRR.NiceMV
