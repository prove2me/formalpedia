-- Prove2me | solution 1 for GlobalTheory.tsum_one_div_rpow_one_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:38.524788+00:00
-- url     : https://prove2.me/submissions/b1a87028-768b-43c9-a91c-b69721eb551c

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
import Theorems.hex_93.hex_50.Thm_GlobalTheory_sum_range_one_div_rpow_one_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s) ≤ 1 + 1 / s := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun k => ?_
  calc ∑ n ∈ Finset.range k, 1 / (n : ℝ) ^ (1 + s)
      ≤ ∑ n ∈ Finset.range (k + 2), 1 / (n : ℝ) ^ (1 + s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun n _ _ => by positivity)
    _ ≤ 1 + (1 - 1 / ((k : ℝ) + 1) ^ s) / s := sum_range_one_div_rpow_one_add_le hs k
    _ ≤ 1 + 1 / s := by
        have : 0 ≤ 1 / ((k : ℝ) + 1) ^ s := by positivity
        gcongr
        linarith
end GlobalTheory
