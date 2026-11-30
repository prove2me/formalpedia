-- Prove2me | solution 1 for ClassNumberFormula.exists_nat_kroneckerSymbol_eq_neg_one
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-11-28T10:47:02.429679+00:00
-- url     : https://prove2.me/submissions/e612aa76-05a1-4fd2-8fb5-a0547e38c93a

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.unusedVariables false

open ClassNumberFormula
open ZMod

private lemma kroneckerTwo_four : kroneckerTwo (4 : ℤ) = 0 := by
  -- `kroneckerTwo d = χ₈ d`, and `χ₈` vanishes on even integers.
  change χ₈ (4 : ℤ) = 0
  rw [χ₈_int_eq_if_mod_eight]
  simp

private lemma two_dvd_four : (2 : ℕ) ∣ 4 := ⟨2, rfl⟩

private lemma not_isUnit_zero_zmod4 : ¬ IsUnit (0 : ZMod 4) := by
  haveI : Fact (1 < (4 : ℕ)) := ⟨by norm_num⟩
  exact not_isUnit_zero

private lemma coprime_four_of_odd {n : ℕ} (h : Odd n) : Nat.Coprime n 4 := by
  change Nat.Coprime n (2 ^ 2)
  rw [Nat.coprime_pow_right_iff (by omega : 0 < 2), Nat.coprime_comm]
  exact Nat.coprime_two_left.mpr h

private lemma odd_of_coprime_four {n : ℕ} (h : Nat.Coprime n 4) : Odd n := by
  have h2 : Nat.Coprime n 2 := Nat.Coprime.coprime_dvd_right two_dvd_four h
  exact Nat.coprime_two_left.mp (Nat.coprime_comm.mpr h2)

private lemma not_two_dvd_of_odd {n : ℕ} (h : Odd n) : ¬ 2 ∣ n :=
  fun hd => (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd)) h

private lemma jacobiSym_four_of_odd {n : ℕ} (hodd : Odd n) : jacobiSym (4 : ℤ) n = 1 := by
  have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
  rw [h4]
  refine jacobiSym.sq_one' ?_
  rw [Int.gcd_eq_natAbs]
  change Nat.gcd 2 n = 1
  exact Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_two_left.mpr hodd)

private lemma principal_eq_kronecker_four (n : ℕ) :
    (1 : DirichletCharacter ℂ 4) n = (kroneckerSymbol (4 : ℤ) n : ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hL : (1 : DirichletCharacter ℂ 4) (0 : ℕ) = 0 :=
      MulChar.map_nonunit _ not_isUnit_zero_zmod4
    have hR : kroneckerSymbol (4 : ℤ) 0 = 0 := by simp [kroneckerSymbol]
    rw [hL, hR]; norm_num
  · have hχ8 := kroneckerTwo_four
    by_cases heven : Even n
    · -- Even positive `n`: both sides vanish.
      have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
      have hfacpos : 0 < n.factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
      have hpow : (0 : ℤ) ^ n.factorization 2 = 0 := zero_pow hfacpos.ne'
      have hR : kroneckerSymbol (4 : ℤ) n = 0 := by
        simp [kroneckerSymbol, hn0, hχ8, hpow]
      have hL : (1 : DirichletCharacter ℂ 4) n = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc => (Nat.not_odd_iff_even.mpr heven) (odd_of_coprime_four hc)
      rw [hL, hR]; norm_num
    · -- Odd `n`: both sides equal 1.
      have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      have hfac0 : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hodd)
      have hjac := jacobiSym_four_of_odd hodd
      have hR : kroneckerSymbol (4 : ℤ) n = 1 := by
        simp [kroneckerSymbol, hn0, hχ8, hfac0, pow_zero, Nat.div_one, hjac]
      have hL : (1 : DirichletCharacter ℂ 4) n = 1 := by
        apply MulChar.one_apply
        rw [ZMod.isUnit_iff_coprime]
        exact coprime_four_of_odd hodd
      rw [hL, hR]; norm_num

/-- Counterexample: for `d = 4` the Kronecker symbol is the principal character mod `4`,
which never takes the value `-1`. -/
theorem solution :
    ¬ (∀ (d : ℤ) (hd : 2 < |d|)
        (χ : DirichletCharacter ℂ d.natAbs)
        (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)),
        ∃ n : ℕ, χ n = -1) := by
  intro H
  have hd : 2 < |(4 : ℤ)| := by norm_num
  let χ : DirichletCharacter ℂ (4 : ℤ).natAbs := 1
  have hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (4 : ℤ) n : ℂ) :=
    principal_eq_kronecker_four
  obtain ⟨n, hn⟩ := H (4 : ℤ) hd χ hχ
  by_cases hu : IsUnit (n : ZMod 4)
  · have h1 : χ n = 1 := by
      change (1 : DirichletCharacter ℂ 4) n = 1
      exact MulChar.one_apply hu
    rw [h1] at hn
    exact (by norm_num : (1 : ℂ) ≠ -1) hn
  · have h0 : χ n = 0 := by
      change (1 : DirichletCharacter ℂ 4) n = 0
      exact MulChar.map_nonunit _ hu
    rw [h0] at hn
    exact (by norm_num : (0 : ℂ) ≠ -1) hn
