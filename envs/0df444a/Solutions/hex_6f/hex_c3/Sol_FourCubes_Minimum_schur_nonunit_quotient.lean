-- Prove2me | solution 1 for FourCubes.Minimum.schur_nonunit_quotient
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:48:20.928856+00:00
-- url     : https://prove2.me/submissions/f09cf8e5-4fa3-4d86-b11e-575ea48d6197

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

set_option autoImplicit false


section

/-! Arithmetic certificates for the Schur replacement of the prime-selection
step in Section 4. -/
namespace FourCubes.Minimum



/-- On the Schur progression the difference of the two polynomial
values is divisible by the modulus times the base value. -/
private theorem schur_quotient_of_dvd_difference {modulus base value : ℤ}
    (h : modulus * base ∣ value - base) :
    ∃ quotient : ℤ, value = base * quotient ∧ quotient ≡ 1 [ZMOD modulus] := by
  obtain ⟨k, hk⟩ := h
  refine ⟨1 + modulus*k, ?_, ?_⟩
  · calc
      value = base + (value - base) := by omega
      _ = base * (1 + modulus*k) := by rw [hk]; ring
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-k, by ring⟩





end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open Polynomial

/-- Schur's construction for an arbitrary nonconstant integer polynomial.
The modulus lists the primes to be avoided via its prime factors. -/
theorem _root_.solution (f : ℤ[X]) (hf : 0 < f.natDegree)
    (modulus : ℤ) (hm : modulus ≠ 0) :
    ∃ a t quotient : ℤ,
      f.eval (a + modulus * f.eval a * t) = f.eval a * quotient ∧
      quotient ≡ 1 [ZMOD modulus] ∧ quotient.natAbs ≠ 1 := by
  have hfne : f ≠ 0 := by
    rintro rfl
    simp at hf
  obtain ⟨a, ha⟩ : ∃ a : ℤ, f.eval a ≠ 0 := by
    by_contra! h
    exact hfne (zero_of_eval_zero f h)
  let step : ℤ := modulus * f.eval a
  have hs : step ≠ 0 := mul_ne_zero hm ha
  let g := f.comp (C step * X + C a)
  have hg : 0 < g.natDegree := by
    have hl : (C step * X + C a).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X _ hs]
      rw [natDegree_C_mul_X _ hs, natDegree_C]
      decide
    change 0 < (f.comp (C step * X + C a)).natDegree
    rw [natDegree_comp, hl, mul_one]
    exact hf
  have hgc (b : ℤ) : g - C b ≠ 0 := by
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_C] at hh
    omega
  have hgn : g ≠ 0 := by
    intro h
    simp [h] at hg
  let b := f.eval a
  let obstruction := g * (g - C b) * (g - C (-b))
  have hobs : obstruction ≠ 0 := mul_ne_zero (mul_ne_zero hgn (hgc b)) (hgc (-b))
  obtain ⟨t, ht⟩ : ∃ t : ℤ, obstruction.eval t ≠ 0 := by
    by_contra! h
    exact hobs (zero_of_eval_zero obstruction h)
  have heval : g.eval t = f.eval (a + step * t) := by
    simp [g, eval_comp, add_comm]
  have hd : step ∣ a + step*t - a := ⟨t, by ring⟩
  obtain ⟨q, hq, hmod⟩ := schur_quotient_of_dvd_difference
    (dvd_trans hd (sub_dvd_eval_sub (a + step*t) a f))
  refine ⟨a, t, q, hq, hmod, ?_⟩
  intro hunit
  have hsign : q = 1 ∨ q = -1 := by omega
  simp only [obstruction, eval_mul, eval_sub, eval_C, heval, hq] at ht
  rcases hsign with rfl | rfl <;> simp [b] at ht



end FourCubes.Minimum

end
