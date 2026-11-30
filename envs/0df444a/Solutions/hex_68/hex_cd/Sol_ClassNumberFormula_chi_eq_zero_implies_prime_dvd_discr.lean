-- Prove2me | solution 1 for ClassNumberFormula.chi_eq_zero_implies_prime_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:26:58.602096+00:00
-- url     : https://prove2.me/submissions/d44305cb-af7c-4be4-a62e-48dad2aa8b8f

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

private lemma int_cast_eq_zero {n : ℤ} (h : (n : ℂ) = 0) : n = 0 := by
  exact_mod_cast h

private lemma kroneckerSymbol_eq_zero_of_chi
    {K : Type*} [Field K] [NumberField K] [NeZero (discr K).natAbs]
    {χ : DirichletCharacter ℂ (discr K).natAbs}
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    {p : ℕ} (hχp : χ p = 0) :
    ClassNumberFormula.kroneckerSymbol (discr K) p = 0 :=
  int_cast_eq_zero ((hχ p).symm.trans hχp)

private lemma factorization_two_eq_zero_of_odd {p : ℕ} (hp : Odd p) :
    p.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h =>
    Nat.not_even_iff_odd.2 hp (even_iff_two_dvd.2 h)

private lemma factorization_two_of_two : (2 : ℕ).factorization 2 = 1 := by
  simp [Nat.Prime.factorization_self Nat.prime_two]

/-- Odd-prime case: Kronecker reduces to Jacobi. -/
private lemma dvd_of_kroneckerSymbol_eq_zero_odd
    (d : ℤ) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hks : ClassNumberFormula.kroneckerSymbol d p = 0) :
    (p : ℤ) ∣ d := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hodd : Odd p := Nat.Prime.odd_of_ne_two hp h2
  have hfac := factorization_two_eq_zero_of_odd hodd
  unfold ClassNumberFormula.kroneckerSymbol at hks
  simp only [hp0, ↓reduceIte, hfac, pow_zero, one_mul, Nat.div_one] at hks
  letI : NeZero p := ⟨hp0⟩
  have hnc : d.gcd ↑p ≠ 1 := (jacobiSym.eq_zero_iff_not_coprime (a := d) (b := p)).1 hks
  have hgeq : d.gcd (p : ℤ) = Nat.gcd d.natAbs p := Int.gcd_eq_natAbs
  rw [hgeq] at hnc
  have hdiv : p ∣ d.natAbs := by
    have hg_dvd : Nat.gcd d.natAbs p ∣ p := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime hp).1 hg_dvd with hg1 | hgp
    · exact (hnc hg1).elim
    · exact hgp ▸ Nat.gcd_dvd_left _ _
  exact (Int.dvd_natAbs).1 (Int.ofNat_dvd.2 hdiv)

/-- Prime `2` case: Kronecker is `χ₈`. -/
private lemma dvd_of_kroneckerSymbol_eq_zero_two
    (d : ℤ) (hks : ClassNumberFormula.kroneckerSymbol d 2 = 0) :
    (2 : ℤ) ∣ d := by
  unfold ClassNumberFormula.kroneckerSymbol at hks
  simp only [Nat.succ_ne_zero, ↓reduceIte, factorization_two_of_two, pow_one,
    Nat.div_self (by decide : 0 < (2 : ℕ)), jacobiSym.one_right, mul_one] at hks
  -- hks : kroneckerTwo d = 0
  change ClassNumberFormula.kroneckerTwo d = 0 at hks
  unfold ClassNumberFormula.kroneckerTwo at hks
  have hmod := ZMod.χ₈_int_eq_if_mod_eight d
  have heven : d % 2 = 0 := by
    by_contra hodd
    have hks' : (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) = 0 := by
      simpa [hmod, hodd] using hks
    by_cases h17 : d % 8 = 1 ∨ d % 8 = 7
    · simp [h17] at hks'
    · simp [h17] at hks'
  exact (Int.dvd_iff_emod_eq_zero).2 heven

theorem solution (K : Type*) [Field K] [NumberField K]
    [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = 0) :
    (p : ℤ) ∣ discr K := by
  have hks := kroneckerSymbol_eq_zero_of_chi hχ hχp
  by_cases h2 : p = 2
  · subst h2
    exact dvd_of_kroneckerSymbol_eq_zero_two (discr K) hks
  · exact dvd_of_kroneckerSymbol_eq_zero_odd (discr K) hp h2 hks
