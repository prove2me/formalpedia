-- Prove2me | solution 1 for DirichletTransform.TwoVariable.hasSum_quadraticSeries_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:03.112893+00:00
-- url     : https://prove2.me/submissions/0d3315c1-2abb-4cd0-ac0c-c99230795761

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Theorems.hex_ec.hex_d7.Thm_Complex_hasSum_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_00.hex_8c.Thm_ascPochhammer_add_eval


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a c w : ℂ) (m : ℕ) (hw : ‖w‖ < 1) :
    HasSum (fun k => quadraticSeriesCoeff a c m k * w ^ (2 * (m + k)))
      (((ascPochhammer ℂ (2 * m)).eval a /
        ((ascPochhammer ℂ m).eval c * m.factorial)) * w ^ (2 * m) /
          (1 + w ^ 2) ^ (a + (2 * m : ℕ))) := by
  have hw' : ‖-(w ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw (by decide)
  have H := (hasSum_ascPochhammer_mul_pow_div_factorial (a + (2 * m : ℕ))
    (-(w ^ 2)) hw').mul_left
      (((ascPochhammer ℂ (2 * m)).eval a /
        ((ascPochhammer ℂ m).eval c * m.factorial)) * w ^ (2 * m))
  convert! H using 1
  · ext k
    rw [quadraticSeriesCoeff, ascPochhammer_add_eval]
    rw [show w ^ (2 * (m + k)) = w ^ (2 * m) * w ^ (2 * k) by rw [Nat.mul_add, pow_add]]
    rw [show (-(w ^ 2)) ^ k = (-1 : ℂ) ^ k * w ^ (2 * k) by rw [neg_pow, pow_mul]]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [sub_neg_eq_add, div_eq_mul_inv, one_mul]
end DirichletTransform.TwoVariable
