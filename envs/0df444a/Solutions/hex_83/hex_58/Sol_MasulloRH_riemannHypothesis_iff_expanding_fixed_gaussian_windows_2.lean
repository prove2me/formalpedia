-- Prove2me | solution 2 for MasulloRH.riemannHypothesis_iff_expanding_fixed_gaussian_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:24:00.913381+00:00
-- url     : https://prove2.me/submissions/b7c6c5ff-898d-4b6e-bbd2-617dff916f8b

import Theorems.hex_63.hex_1b.Thm_MasulloRH_riemannHypothesis_iff_fixed_gaussian_approximation
import Theorems.hex_84.hex_81.Thm_MasulloRH_finite_theta_approximation_excludes_rectangle_zeros
import Theorems.hex_2f.hex_f6.Thm_MasulloRH_finite_theta_energy_approximation_of_mertens_bound
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MasulloRH.FixedGaussianTest MasulloRH.GaussianApproximation MeasureTheory

private theorem edges (k : ℕ) : fullCenter k - fullWidth k = left k ∧
    fullCenter k + fullWidth k = upper k := by
  unfold fullCenter fullWidth
  constructor <;> ring

private theorem inside (k : ℕ) :
    (1 / 2 : ℝ) < left k ∧ left k < upper k ∧ upper k < 1 := by
  have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsmall := div_le_self (by norm_num : (0 : ℝ) ≤ 12287 / 32768) hden
  have hpos : 0 < (12287 / 32768 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hl : left k < right := by unfold left right; linarith
  exact ⟨by unfold left; linarith, hl.trans_le (le_max_left _ _),
    max_lt (by norm_num [right]) (sub_lt_self _ (by positivity))⟩

private theorem weighted_residual_integrable {m : ℕ} (a : Fin m → ℂ) (y : Fin m → ℝ)
    (c b : ℝ) (hl : 0 < c - b) (hr : c + b < 1) :
    Integrable (fun x : ℝ =>
      Real.exp (2 * c * x + 2 * b * |x|) * ‖residual 0 a y x‖ ^ 2) :=
  (MasulloRH.finite_theta_approximation_excludes_rectangle_zeros.1 m 0 c b 1 a y
    (by norm_num) (by norm_num) hl hr).1

private theorem restrict_energy {m : ℕ} (a : Fin m → ℂ) (y : Fin m → ℝ) (k : ℕ) :
    energy (center k) (width k) (residual 0 a y) ≤
      energy (fullCenter k) (fullWidth k) (residual 0 a y) := by
  have ha : 0 < left k := by linarith [(inside k).1]
  have hleft : center k - width k = left k := by unfold center width; ring
  have hright : center k + width k = right := by unfold center width; ring
  apply integral_mono
    (weighted_residual_integrable a y _ _ (by rwa [hleft]) (by norm_num [hright, right]))
    (weighted_residual_integrable a y _ _ (by rwa [(edges k).1]) (by rw [(edges k).2]; exact (inside k).2.2))
  intro x
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have hwidth : 0 ≤ upper k - right := sub_nonneg.mpr (le_max_left _ _)
  have hs : 0 ≤ x + |x| := by linarith [neg_abs_le x]
  unfold center width fullCenter fullWidth
  nlinarith only [mul_nonneg hwidth hs]

theorem solution : RiemannHypothesis ↔ ∀ k : ℕ, FullApprox k := by
  constructor
  · intro hRH k ε hε
    obtain ⟨hL, hLR, hR⟩ := inside k
    let t := (left k - 1 / 2) / 2
    have ht : 0 < t := by dsimp [t]; linarith
    have hM := moebius_summatory_rpow_bound_of_riemannHypothesis hRH t ht
    obtain ⟨m, a, y, _, he⟩ := MasulloRH.finite_theta_energy_approximation_of_mertens_bound
      (1 / 2 + t) (fullCenter k) (fullWidth k) 0 ε (by linarith) (by dsimp [fullWidth]; linarith)
      (by norm_num) (by rw [(edges k).1]; dsimp [t]; linarith) (by rwa [(edges k).2]) hM hε
    exact ⟨m, a, y, he⟩
  · intro h
    apply MasulloRH.riemannHypothesis_iff_fixed_gaussian_approximation.mpr
    intro k ε hε
    obtain ⟨m, a, y, hsmall⟩ := h k ε hε
    exact ⟨m, a, y, (restrict_energy _ _ k).trans_lt hsmall⟩
