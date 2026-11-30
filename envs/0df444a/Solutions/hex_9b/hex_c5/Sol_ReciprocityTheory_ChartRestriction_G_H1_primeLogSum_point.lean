-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:46.311713+00:00
-- url     : https://prove2.me/submissions/187a24a1-f2ef-47c2-9e88-111d1adbc566

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Theorems.hex_7b.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_div_le_factorization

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
theorem _root_.solution (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    (N : ℝ) * (Real.log p / p) ≤
      ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p + Real.log p := by
  have hv := primeLogSum_div_le_factorization N p hp hpN
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hnat : N ≤ N.factorial.factorization p * p + p := by
    have h1 := Nat.div_add_mod N p
    have h2 := Nat.mod_lt N hp.pos
    have h3 : N / p * p ≤ N.factorial.factorization p * p := by
      first
      | exact Nat.mul_le_mul_right p hv
      | exact Nat.mul_le_mul_right hv
      | nlinarith
    linarith
  have hN : (N:ℝ) ≤ ((N.factorial.factorization p : ℕ) : ℝ) * p + p := by exact_mod_cast hnat
  rw [← mul_div_assoc]
  first
  | rw [div_le_iff₀ hpp]
  | rw [div_le_iff hpp]
  nlinarith [mul_le_mul_of_nonneg_right hN hlog]
end ReciprocityTheory.ChartRestriction.G.H1
