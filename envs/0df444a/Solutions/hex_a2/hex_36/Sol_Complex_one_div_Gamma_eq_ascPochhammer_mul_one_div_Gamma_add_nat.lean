-- Prove2me | solution 1 for Complex.one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:04.269438+00:00
-- url     : https://prove2.me/submissions/b99d1ed4-ef76-49a2-9cb4-ecd2a97e6b23

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (z : ℂ) (n : ℕ) :
    (Gamma z)⁻¹ = (ascPochhammer ℂ n).eval z * (Gamma (z + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
      simp only [Nat.cast_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
      ring_nf
end Complex
