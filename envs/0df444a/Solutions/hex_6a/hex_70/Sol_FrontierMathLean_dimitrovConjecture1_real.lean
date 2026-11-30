-- Prove2me | solution 1 for FrontierMathLean.dimitrovConjecture1_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T08:59:06.662363+00:00
-- url     : https://prove2.me/submissions/c418b1d6-16bd-49ce-92b6-1480423a8b0b

import Definitions.hex_b8.hex_2f.Def_FrontierMathLean_ThreeTermInequality
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Definitions.hex_f2.hex_61.Def_FrontierMathLean_DimitrovConjecture1
import Theorems.hex_44.hex_c3.Thm_FrontierMathLean_one_add_le_dedekindPsi
import Theorems.hex_a5.hex_f9.Thm_FrontierMathLean_one_add_le_sigmaOne
import Theorems.hex_f3.hex_7c.Thm_FrontierMathLean_totient_le_sub_one
import Theorems.hex_34.hex_f7.Thm_FrontierMathLean_paper_bound_eq_normalized
import Theorems.hex_3c.hex_f4.Thm_FrontierMathLean_three_term_power_inequality


set_option autoImplicit false
open Finset
open scoped ArithmeticFunction.sigma
open FrontierMathLean
namespace FrontierMathLean
theorem _root_.solution (k n : ℕ) (_hk : 1 ≤ k) (hn : 2 ≤ n) :
    (5 * ((n : ℝ) ^ 2 - 1) ^ k
          + 2 * ((n : ℝ) + 1) ^ (2 * k)
          + 2 * ((n : ℝ) - 1) ^ (2 * k)) /
        (((n : ℝ) ^ 2 - 1) ^ k) ≤
      ((n.totient : ℝ) ^ k + (dedekindPsi n : ℝ) ^ k
          + (ArithmeticFunction.sigma 1 n : ℝ) ^ k) *
        (((n.totient : ℝ) ^ k)⁻¹ + ((dedekindPsi n : ℝ) ^ k)⁻¹
          + ((ArithmeticFunction.sigma 1 n : ℝ) ^ k)⁻¹) := by
  have hnpos : 0 < n := by omega
  have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have htotient_pos_nat : 0 < n.totient := Nat.totient_pos.mpr hnpos
  have htotient_pos : (0 : ℝ) < n.totient := by exact_mod_cast htotient_pos_nat
  have htotient_le : (n.totient : ℝ) ≤ (n : ℝ) - 1 := by
    rw [← hcast_sub]
    exact_mod_cast totient_le_sub_one hn
  have hu : (0 : ℝ) < (n : ℝ) - 1 := by
    rw [← hcast_sub]
    exact_mod_cast (show 0 < n - 1 by omega)
  have huv : (n : ℝ) - 1 ≤ (n : ℝ) + 1 := by linarith
  have hpsi : (n : ℝ) + 1 ≤ dedekindPsi n := by
    exact_mod_cast one_add_le_dedekindPsi hn
  have hsigma : (n : ℝ) + 1 ≤ ArithmeticFunction.sigma 1 n := by
    exact_mod_cast one_add_le_sigmaOne hn
  have hfactor : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
  rw [hfactor, paper_bound_eq_normalized hu (by linarith : (0 : ℝ) < (n : ℝ) + 1) k]
  exact three_term_power_inequality htotient_pos hu htotient_le huv hpsi hsigma
end FrontierMathLean
