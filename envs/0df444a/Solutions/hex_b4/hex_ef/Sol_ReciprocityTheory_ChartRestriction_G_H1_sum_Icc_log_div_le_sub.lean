-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.sum_Icc_log_div_le_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:00.213999+00:00
-- url     : https://prove2.me/submissions/3949856b-3eba-4a47-9f26-529317e4033f

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Theorems.hex_ba.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_tele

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
theorem _root_.solution (k : ℕ) :
    ∑ n ∈ Finset.Icc 31 (30 + k), Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (Real.log ((30 : ℕ) : ℝ) + 1) / (((30 : ℕ) : ℝ) - 1) -
        (Real.log ((30 + k : ℕ) : ℝ) + 1) / (((30 + k : ℕ) : ℝ) - 1) := by
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num)]
    simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega)]
    have ht := primeLogSum_tele (30 + k) (by omega)
    linarith
end ReciprocityTheory.ChartRestriction.G.H1
