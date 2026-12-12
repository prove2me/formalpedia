-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSumFin_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:09:13.587167+00:00
-- url     : https://prove2.me/submissions/d7fe89da-e122-4ca5-9b92-47473c80b6c1

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_02.hex_5c.Thm_MechanismStoppingDualityCore_qAdd_mul
import Theorems.hex_ea.hex_7e.Thm_MechanismStoppingDualityCore_qEq_refl
import Theorems.hex_1e.hex_65.Thm_MechanismStoppingDualityCore_qEq_symm
import Theorems.hex_c7.hex_30.Thm_MechanismStoppingDualityCore_qEq_trans
import Theorems.hex_cb.hex_9d.Thm_MechanismStoppingDualityCore_qMul_zero_left

open MechanismStoppingDualityCore

theorem solution (f : Nat → RatQ) (c : RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul (f k) c) n) (qMul (qSumFin f n) c) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero_left c)
  | succ n ih =>
      unfold qSumFin
      exact qEq_trans (qAdd_congr ih (qEq_refl _)) (qEq_symm (qAdd_mul _ _ c))
