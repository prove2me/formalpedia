-- Prove2me | solution 1 for PlancherelHookResolventSharp.indicial_root_flip_and_log_coeff_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:13:46.96741+00:00
-- url     : https://prove2.me/submissions/e664d2d3-8e75-42b9-93a5-1c79a8b257ec

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (theta_num : Int) :
    -- With theta = theta_num / 2 (cleared by multiplying by 1):
    -- r = 1 indicial: 32 * theta * (theta - 1) + 16 * theta = 8 * theta_num * (theta_num - 1)
    --   (vanishes at theta = 0 and theta = +1/2, i.e. theta_num = 1!)
    -- r = 2 indicial: -32 * theta * (theta - 1) - 48 * theta = -8 * theta_num * (theta_num + 1)
    --   (vanishes at theta = 0 and theta = -1/2, i.e. theta_num = -1: sqrt(n)-EXTINCTION!)
    -- Log coeff c = -1/4: r = 1 gives 32*(-1/4)*(-1) + 16*(-1/4) = +4;
    --                     r = 2 gives -32*(-1/4)*(-1) - 48*(-1/4) = +4!
    (8 * theta_num * (theta_num - 2) + 8 * theta_num = 8 * theta_num * (theta_num - 1)) ∧
    (-8 * theta_num * (theta_num - 2) - 24 * theta_num = -8 * theta_num * (theta_num + 1)) ∧
    (32 * (-1) * (-1) + 16 * (-1) = 4 * 4) ∧
    ((-32) * (-1) * (-1) - 48 * (-1) = 4 * 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
  · rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
  · decide
  · decide
