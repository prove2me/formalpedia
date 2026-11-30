-- Prove2me | solution 1 for BosonicResources.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:47:42.075923+00:00
-- url     : https://prove2.me/submissions/f189763a-30cd-4eb6-a0a4-1a51d0b3de22

import Mathlib
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Theorems.hex_36.hex_69.Thm_BosonicResources_theorem_S6
import Theorems.hex_d8.hex_bf.Thm_BosonicResources_theorem_S4
import Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-- Enlarging the bound on the covariance matrix: `Σ ⪯ E·1` and `E ≤ E'` give `Σ ⪯ E'·1`. -/
private lemma bound_mono {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (E E' : ℝ) (h : E ≤ E')
    (hS : (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef) :
    (E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef := by
  have e : E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S =
      (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S) +
        (E' - E) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [sub_smul]
    abel
  rw [e]
  exact hS.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr h))

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / ε ^ 2) ≤ N) ∧
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsPure ρ → IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N) := by
  obtain ⟨c₁, hc₁, ε₁, hε₁, E₁, n₁, h₁⟩ := theorem_S6
  obtain ⟨c₂, hc₂, ε₂, hε₂, E₂, n₂, h₂⟩ := theorem_S4
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos,
    max E₁ E₂, max (max n₁ n₂) 1, ?_⟩
  intro n hn ε hε hεlt N P
  have hn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hεlt₁ : ε < ε₁ := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεlt₂ : ε < ε₂ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · -- arbitrary measurements: the passive states of Theorem S6 have zero mean
    have hS6 := h₁ n hn₁ ε hε hεlt₁ N P (fun ρ μ S hpas hG hS => by
      have hμ : μ = 0 := (passive_gauge_invariance ρ hpas μ S hG).1
      rw [hμ] at hG
      exact H ρ S hG (bound_mono S E₁ _ (le_max_left _ _) hS))
    have hx : 0 ≤ (n : ℝ) ^ 2 / ε ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hx).trans hS6
  · -- pure states: Theorem S4
    have hS4 := h₂ n hn₂ ε hε hεlt₂ N P (fun ρ S hpure hG hS =>
      H ρ S hpure hG (bound_mono S E₂ _ (le_max_right _ _) hS))
    have hlog : 0 ≤ Real.log ((n : ℝ) / ε) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      linarith
    have hx : 0 ≤ (n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε)) := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hx).trans hS4
