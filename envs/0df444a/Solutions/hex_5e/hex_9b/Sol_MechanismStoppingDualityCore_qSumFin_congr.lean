-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSumFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:08:23.91992+00:00
-- url     : https://prove2.me/submissions/2793a309-4a46-47ce-9821-27b271bf03a9

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_ea.hex_7e.Thm_MechanismStoppingDualityCore_qEq_refl

open MechanismStoppingDualityCore

theorem solution {f g : Nat → RatQ} (n : Nat)
    (h : ∀ k, k < n → qEq (f k) (g k)) : qEq (qSumFin f n) (qSumFin g n) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ n ih =>
      unfold qSumFin
      exact qAdd_congr (ih (fun k hk => h k (by omega))) (h n (by omega))
