-- Prove2me | solution 2 for GroundTheory.PAdicHodge.tendsto_fwdConst_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:44.449582+00:00
-- url     : https://prove2.me/submissions/84dfcb26-1576-4d24-8138-b7c8f7f63267

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Theorems.hex_0d.hex_3f.Thm_GroundTheory_PAdicHodge_tendsto_mul_pow_pow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
namespace GroundTheory.PAdicHodge
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    Tendsto (fun k : ℕ => ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1)) atTop (𝓝 0) := by
  have := tendsto_mul_pow_pow_sub_one (A := (ρ ^ c)⁻¹) (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hq
  refine this.congr fun k => ?_
  rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
end GroundTheory.PAdicHodge
