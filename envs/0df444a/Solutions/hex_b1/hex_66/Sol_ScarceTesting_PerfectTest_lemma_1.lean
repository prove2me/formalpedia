-- Prove2me | solution 1 for ScarceTesting.PerfectTest.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T12:06:09.905293+00:00
-- url     : https://prove2.me/submissions/8db346ca-01ff-4292-a88c-31707f408be9

import Mathlib
import Definitions.hex_a9.hex_17.Def_ScarceTesting_PerfectTest_Setting

open ScarceTesting.PerfectTest

theorem solution (c φ σ μ : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hφ0 : 0 ≤ φ) (hφσ : φ ≤ σ) (hσ1 : σ ≤ 1)
    (hσ0 : 0 < σ) (hφ1 : φ < 1)
    (hμ : μ ∈ Set.Icc (0:ℝ) 1) :
    (tL c φ σ < μ → μ < tH c φ σ →
      0 < Vtest c φ σ μ ∧
      c * (μ * σ + (1 - μ) * φ) < μ * σ ∧
      μ * (1 - σ) < c * (μ * (1 - σ) + (1 - μ) * (1 - φ))) ∧
    (μ ≤ tL c φ σ →
      Vtest c φ σ μ = 0 ∧
      μ * σ ≤ c * (μ * σ + (1 - μ) * φ) ∧
      μ * (1 - σ) ≤ c * (μ * (1 - σ) + (1 - μ) * (1 - φ)) ∧
      μ ≤ c) ∧
    (tH c φ σ ≤ μ →
      Vtest c φ σ μ = 0 ∧
      c * (μ * σ + (1 - μ) * φ) ≤ μ * σ ∧
      c * (μ * (1 - σ) + (1 - μ) * (1 - φ)) ≤ μ * (1 - σ) ∧
      c ≤ μ) := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hc : 0 < 1 - c := by linarith
  have hDL : 0 < c * φ + (1 - c) * σ := by nlinarith [mul_pos hc hσ0, mul_nonneg hc0.le hφ0]
  have hDH : 0 < c * (1 - φ) + (1 - c) * (1 - σ) := by
    nlinarith [mul_pos hc0 (sub_pos.2 hφ1), mul_nonneg hc.le (sub_nonneg.2 hσ1)]
  have hV : Vtest c φ σ μ =
      max 0 (μ * σ - c * (μ * σ + (1 - μ) * φ)) +
      max 0 (μ * (1 - σ) - c * (μ * (1 - σ) + (1 - μ) * (1 - φ))) - max 0 (μ - c) := by
    simp [Vtest, Utest, UnoTest]
  have hsum : (μ * σ - c * (μ * σ + (1 - μ) * φ)) +
      (μ * (1 - σ) - c * (μ * (1 - σ) + (1 - μ) * (1 - φ))) = μ - c := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2
    rw [tL, div_lt_iff₀ hDL] at h1
    rw [tH, lt_div_iff₀ hDH] at h2
    have hx : 0 < μ * σ - c * (μ * σ + (1 - μ) * φ) := by nlinarith
    have hy : μ * (1 - σ) - c * (μ * (1 - σ) + (1 - μ) * (1 - φ)) < 0 := by nlinarith
    refine ⟨?_, by linarith, by linarith⟩
    rw [hV, max_eq_right hx.le, max_eq_left hy.le]
    rcases le_total 0 (μ - c) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · intro h1
    rw [tL, le_div_iff₀ hDL] at h1
    have hx : μ * σ - c * (μ * σ + (1 - μ) * φ) ≤ 0 := by nlinarith
    have hμc : μ ≤ c := by
      by_contra hcon
      replace hcon := not_le.mp hcon
      nlinarith [mul_nonneg (mul_nonneg hc0.le (sub_nonneg.2 hμ1)) (sub_nonneg.2 hφσ), mul_pos hσ0 (sub_pos.2 hcon)]
    have hy : μ * (1 - σ) - c * (μ * (1 - σ) + (1 - μ) * (1 - φ)) ≤ 0 := by
      nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hφσ), mul_nonneg hc.le (mul_nonneg hμ0 (sub_nonneg.2 hφσ)),
        mul_nonneg (sub_nonneg.2 hμc) (sub_nonneg.2 hφσ), mul_nonneg (sub_nonneg.2 hμc) (sub_pos.2 hφ1).le]
    refine ⟨?_, by linarith, by linarith, hμc⟩
    rw [hV, max_eq_left hx, max_eq_left hy, max_eq_left (by linarith)]; ring
  · intro h1
    rw [tH, div_le_iff₀ hDH] at h1
    have hy : 0 ≤ μ * (1 - σ) - c * (μ * (1 - σ) + (1 - μ) * (1 - φ)) := by nlinarith
    have hμc : c ≤ μ := by nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hφσ), mul_pos hc0 hσ0]
    have hx : 0 ≤ μ * σ - c * (μ * σ + (1 - μ) * φ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hμc) (sub_nonneg.2 hφσ), mul_nonneg (sub_nonneg.2 hμc) hφ0,
        mul_nonneg (sub_nonneg.2 hμc) hσ0.le, mul_nonneg hc.le (sub_nonneg.2 hφσ)]
    refine ⟨?_, by linarith, by linarith, hμc⟩
    rw [hV, max_eq_right hx, max_eq_right hy, max_eq_right (by linarith)]; linarith
