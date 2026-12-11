-- Prove2me | solution 1 for RiemannZetaZerosOnLineTheorem
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:31.03528+00:00
-- url     : https://prove2.me/submissions/dd76100b-6880-46a4-a755-95c74c0f1844

import Mathlib
import Theorems.hex_a2.hex_85.Thm_AlpoegeClaudeRH_EveryCharacter

theorem solution : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2 := by
  have key : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hre hw1
    have h := AlpoegeClaudeRH.EveryCharacter 1 (1 : DirichletCharacter ℂ 1) w hre (Or.inr hw1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  intro s hz htriv hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hw_re : 1 / 2 < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hw1 : (1 - s) ≠ 1 := by
      intro h
      apply hs0
      linear_combination -h
    have hwn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
      intro n h
      have h2 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hfe := riemannZeta_one_sub hwn hw1
    rw [sub_sub_cancel, hz] at hfe
    have hζw := key (1 - s) hw_re hw1
    have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hwn
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have := Real.pi_ne_zero
      simp [this]
    have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hpi h.1
    have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
      have h0 := hfe.symm
      simp only [mul_eq_zero] at h0
      rcases h0 with (((h | h) | h) | h) | h
      · norm_num at h
      · exact absurd h hpow
      · exact absurd h hΓ
      · exact h
      · exact absurd h hζw
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpiC : (Real.pi : ℂ) ≠ 0 := by
      have := Real.pi_ne_zero
      simp [this]
    have hs_eq : s = -2 * (k : ℂ) := by
      have h3 : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination 2 * hk
      have h4 := mul_left_cancel₀ hpiC h3
      linear_combination -h4
    have hre_eq : s.re = -2 * (k : ℝ) := by
      rw [hs_eq]
      simp
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
      by_contra hneg
      have hneg := not_le.mp hneg
      have hk1 : k ≤ -1 := by
        have : k < 0 := by exact_mod_cast hneg
        omega
      have hk1' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    have hk0' : 0 ≤ k := by exact_mod_cast hk0
    have hkne : k ≠ 0 := by
      rintro rfl
      apply hs0
      rw [hs_eq]
      simp
    have hk1 : 1 ≤ k := by omega
    apply htriv
    refine ⟨(k - 1).toNat, ?_⟩
    have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have hcast' : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
      have := hcast
      push_cast at this
      exact this
    rw [hcast', hs_eq]
    ring
  · exact heq
  · exact absurd hz (key s hgt hs1)
