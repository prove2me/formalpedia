-- Prove2me | solution 1 for MellinDuality.eq_of_pow_four_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:48:21.888666+00:00
-- url     : https://prove2.me/submissions/b964af43-a48e-4c7d-83ec-7ecac0986ba7

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_53.hex_ec.Def_MellinDuality_Basic
public import Theorems.hex_17.hex_7d.Thm_MellinDuality_gi_sq

set_option autoImplicit true
@[expose] public section
public section
open MellinDuality
namespace MellinDuality
theorem _root_.solution {x : GaussianInt} (h : x ^ 4 = 1) :
    x = 1 ∨ x = gi ∨ x = -1 ∨ x = -gi := by
  have e : (x - 1) * (x + 1) * (x - gi) * (x + gi) = 0 := by
    linear_combination (1 - x ^ 2) * gi_sq + h
  rcases mul_eq_zero.1 e with e | e
  · rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact Or.inl (sub_eq_zero.1 e)
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left e)))
    · exact Or.inr (Or.inl (sub_eq_zero.1 e))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left e)))
end MellinDuality
