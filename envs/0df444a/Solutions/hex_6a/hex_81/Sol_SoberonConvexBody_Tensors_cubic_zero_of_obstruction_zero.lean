-- Prove2me | solution 1 for SoberonConvexBody.Tensors.cubic_zero_of_obstruction_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:03.451223+00:00
-- url     : https://prove2.me/submissions/794a3407-427d-4548-a041-636e53c1cb3f

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_1c.hex_27.Thm_SoberonConvexBody_Tensors_A_swap_12
import Theorems.hex_9e.hex_a3.Thm_SoberonConvexBody_Tensors_A_swap_23
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    A tau (q i) (q j) (q k) = 0 := by
  obtain ⟨h123, h023, h013, h012, _⟩ := (obstruction_eq_zero_iff tau q).mp hz
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | contradiction
    | exact h123 | exact h023 | exact h013 | exact h012
    | (rw [A_swap_12]; first | exact h123 | exact h023 | exact h013 | exact h012)
    | (rw [A_swap_23]; first | exact h123 | exact h023 | exact h013 | exact h012)
    | (rw [A_swap_12, A_swap_23]; first | exact h123 | exact h023 | exact h013 | exact h012)
    | (rw [A_swap_23, A_swap_12]; first | exact h123 | exact h023 | exact h013 | exact h012)
    | (rw [A_swap_12, A_swap_23, A_swap_12]; first | exact h123 | exact h023 | exact h013 | exact h012)
end SoberonConvexBody.Tensors
