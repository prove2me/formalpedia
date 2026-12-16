-- Prove2me | solution 1 for ZetaNine.exponentially_small_nonzero_forms_of_zeta_nine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:51.235022+00:00
-- url     : https://prove2.me/submissions/d3db21dd-7c18-468e-874e-175da16ac136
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

end OddZetaBridge

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∃ b a : ℤ,
          (b : ℝ) + (a : ℝ) * (riemannZeta (9 : ℂ)).re ≠ 0 ∧
          |(b : ℝ) + (a : ℝ) * (riemannZeta (9 : ℂ)).re| <
            Real.exp (-(c * (n : ℝ))) := by
  refine ⟨1, one_pos, Filter.Eventually.of_forall fun n => ?_⟩
  obtain ⟨j, k, -, hne, hlt⟩ :=
    OddZetaBridge.exists_small_nonzero_form OddZetaBridge.irrational_zeta_nine_re
      (Real.exp_pos (-(1 * (n : ℝ))))
  refine ⟨-j, k, ?_, ?_⟩
  · push_cast; intro h; apply hne; linarith
  · push_cast
    rwa [show -(j : ℝ) + k * (riemannZeta 9).re = k * (riemannZeta 9).re - j by ring]
