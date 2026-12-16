-- Prove2me | solution 1 for ZetaNine.exponentially_small_independent_forms_of_zeta_nine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:51.166479+00:00
-- url     : https://prove2.me/submissions/81693a19-32fb-4a2b-9381-b6d14a62e3e2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_0c.hex_59.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_nine

namespace OddZetaBridge

/-- `ζ(9)` (as a real number) is irrational, from the published `irrational_nine`. -/
lemma irrational_zeta_nine_re : Irrational ((riemannZeta (9 : ℂ)).re) := by
  obtain ⟨x, hx, h⟩ := OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_nine
  rw [h, Complex.ofReal_re]
  exact hx

/-- Dirichlet's approximation theorem for an irrational `ξ`: for every `ε > 0` there is a
nonzero integer linear form `k ξ - j` with `0 < k` and `|k ξ - j| < ε`. -/
lemma exists_small_nonzero_form {ξ : ℝ} (hξ : Irrational ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j k : ℤ, 0 < k ∧ (k : ℝ) * ξ - j ≠ 0 ∧ |(k : ℝ) * ξ - j| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ hNpos
  refine ⟨j, k, hk, ?_, ?_⟩
  · intro h0
    apply hξ
    refine ⟨(j : ℚ) / k, ?_⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    linarith
  · refine lt_of_le_of_lt hjk ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith

/-- For an irrational `ξ` and `ε > 0`, two non-proportional integer forms `b + a ξ`,
each of absolute value less than `ε`. -/
lemma exists_two_independent_small_forms {ξ : ℝ} (hξ : Irrational ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₁ a₁ b₂ a₂ : ℤ, b₁ * a₂ ≠ b₂ * a₁ ∧
      |(b₁ : ℝ) + a₁ * ξ| < ε ∧ |(b₂ : ℝ) + a₂ * ξ| < ε := by
  obtain ⟨j, k, hk, hne, hlt⟩ := exists_small_nonzero_form hξ hε
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hv : 0 < |(k : ℝ) * ξ - j| := abs_pos.mpr hne
  obtain ⟨j', k', hk', -, hlt'⟩ :=
    exists_small_nonzero_form hξ (lt_min hε (div_pos hv hkR))
  have hk'R : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  refine ⟨-j, k, -j', k', ?_, ?_, ?_⟩
  · intro hprop
    have hprop' : (j : ℝ) * k' = j' * k := by
      have : -j * k' = -j' * k := hprop
      have : j * k' = j' * k := by linarith
      exact_mod_cast this
    -- then `k' (k ξ - j) = k (k' ξ - j')`
    have heq : (k' : ℝ) * ((k : ℝ) * ξ - j) = k * ((k' : ℝ) * ξ - j') := by
      linear_combination -hprop'
    have habs : (k' : ℝ) * |(k : ℝ) * ξ - j| = k * |(k' : ℝ) * ξ - j'| := by
      have := congrArg abs heq
      rwa [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < k'), abs_of_pos hkR] at this
    have h2 : |(k' : ℝ) * ξ - j'| < |(k : ℝ) * ξ - j| / k := lt_of_lt_of_le hlt' (min_le_right _ _)
    rw [lt_div_iff₀ hkR] at h2
    nlinarith
  · push_cast
    rwa [show -(j : ℝ) + k * ξ = k * ξ - j by ring]
  · push_cast
    rw [show -(j' : ℝ) + k' * ξ = k' * ξ - j' by ring]
    exact lt_of_lt_of_le hlt' (min_le_left _ _)

end OddZetaBridge

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∃ b₁ a₁ b₂ a₂ : ℤ,
          b₁ * a₂ ≠ b₂ * a₁ ∧
          |(b₁ : ℝ) + (a₁ : ℝ) * (riemannZeta (9 : ℂ)).re| <
            Real.exp (-(c * (n : ℝ))) ∧
          |(b₂ : ℝ) + (a₂ : ℝ) * (riemannZeta (9 : ℂ)).re| <
            Real.exp (-(c * (n : ℝ))) :=
  ⟨1, one_pos, Filter.Eventually.of_forall fun _ =>
    OddZetaBridge.exists_two_independent_small_forms OddZetaBridge.irrational_zeta_nine_re
      (Real.exp_pos _)⟩
