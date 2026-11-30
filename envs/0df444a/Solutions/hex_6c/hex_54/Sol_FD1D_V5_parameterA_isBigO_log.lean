-- Prove2me | solution 1 for FD1D.V5.parameterA_isBigO_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:07:01.587746+00:00
-- url     : https://prove2.me/submissions/6f8a6f41-e8a7-4403-bb07-97b04e26f952

import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Theorems.hex_5e.hex_41.Thm_FD1D_V5_parameterA_cast_le_log

set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter Asymptotics
namespace FD1D.V5
theorem _root_.solution :
    (fun m : ℕ => (parameterA m : ℝ)) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ)) := by
  refine IsBigO.of_bound (8000 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))]
  exact parameterA_cast_le_log hm
end FD1D.V5
