-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:19.310697+00:00
-- url     : https://prove2.me/submissions/5fd30cee-f94d-45d5-97d8-66ba3fb0525d

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Theorems.hex_17.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_log_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution :
    ∑ p ∈ (Finset.Iic 30).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      Real.log 2 * (1 / 2 + 2 / 6 + 3 / 20 + 3 / 42 + 4 / 110 + 4 / 156 + 5 / 272 + 5 / 342 +
        5 / 506 + 5 / 812) := by
  rw [Finset.sum_filter]
  have hI : Finset.Iic 30 = Finset.range 31 := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [hI]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have b3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have := primeLogSum_log_le 3 2 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b5 : Real.log 5 ≤ 3 * Real.log 2 := by
    have := primeLogSum_log_le 5 3 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b7 : Real.log 7 ≤ 3 * Real.log 2 := by
    have := primeLogSum_log_le 7 3 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b11 : Real.log 11 ≤ 4 * Real.log 2 := by
    have := primeLogSum_log_le 11 4 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b13 : Real.log 13 ≤ 4 * Real.log 2 := by
    have := primeLogSum_log_le 13 4 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b17 : Real.log 17 ≤ 5 * Real.log 2 := by
    have := primeLogSum_log_le 17 5 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b19 : Real.log 19 ≤ 5 * Real.log 2 := by
    have := primeLogSum_log_le 19 5 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b23 : Real.log 23 ≤ 5 * Real.log 2 := by
    have := primeLogSum_log_le 23 5 (by norm_num) (by norm_num)
    exact_mod_cast this
  have b29 : Real.log 29 ≤ 5 * Real.log 2 := by
    have := primeLogSum_log_le 29 5 (by norm_num) (by norm_num)
    exact_mod_cast this
  norm_num
  linarith
end ReciprocityTheory.ChartRestriction.G.H1
