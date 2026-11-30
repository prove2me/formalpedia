-- Prove2me | solution 1 for FactorialHypergraph.loglog_diff_le_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:10.48884+00:00
-- url     : https://prove2.me/submissions/041e0b21-3040-43ed-aa2c-d685eac8df78

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le
import Theorems.hex_36.hex_17.Thm_FactorialHypergraph_log_two_le_log
import Theorems.hex_8c.hex_c2.Thm_FactorialHypergraph_log_sub_log_bounds

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)
      ≤ Real.log n * (invLog n - invLog (n + 1))
        + (1 / (n : ℝ) ^ 2) / (Real.log 2) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have ha : 0 < Real.log n := log_pos_of_two_le hn
  have hab : Real.log n ≤ Real.log (n + 1 : ℕ) := by
    apply Real.log_le_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
    exact_mod_cast Nat.le_succ n
  have hb : 0 < Real.log (n + 1 : ℕ) := lt_of_lt_of_le ha hab
  have hid : Real.log n * (invLog n - invLog (n + 1))
      = (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) := by
    rw [invLog, invLog]
    field_simp
  set a := Real.log n with hadef
  set b := Real.log (n + 1 : ℕ) with hbdef
  -- the difference of the two comparisons
  have hupper : Real.log b - Real.log a ≤ (b - a) / a := (log_sub_log_bounds ha hab).2
  have hgap : (b - a) / a - (b - a) / b = (b - a) ^ 2 / (a * b) := by
    field_simp
  -- `b - a ≤ 1/n`
  have hstep : b - a ≤ 1 / (n : ℝ) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have h := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / (n : ℝ)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have hrw : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
    rw [hrw] at h
    rw [hbdef, hadef, hcast]
    linarith
  have hba : 0 ≤ b - a := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab2 : (Real.log 2) ^ 2 ≤ a * b := by
    have h1 : Real.log 2 ≤ a := log_two_le_log hn
    nlinarith
  have hsq : (b - a) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by nlinarith
  have hfrac : (b - a) ^ 2 / (a * b) ≤ (1 / (n : ℝ) ^ 2) / (Real.log 2) ^ 2 := by
    have hab0 : 0 < a * b := by positivity
    have hlog20 : (0 : ℝ) < (Real.log 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hab0 hlog20]
    have h1 : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [div_pow]; norm_num
    nlinarith [sq_nonneg (b - a), div_nonneg (le_of_lt (by positivity : (0:ℝ) < 1)) (le_of_lt (by positivity : (0:ℝ) < (n:ℝ)^2))]
  rw [hid]
  have := (log_sub_log_bounds ha hab).2
  linarith [hgap, hfrac]
end FactorialHypergraph
