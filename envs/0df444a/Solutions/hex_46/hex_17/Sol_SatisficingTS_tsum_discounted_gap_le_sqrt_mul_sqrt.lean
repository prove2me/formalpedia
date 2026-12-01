-- Prove2me | solution 1 for SatisficingTS.tsum_discounted_gap_le_sqrt_mul_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:30:42.082916+00:00
-- url     : https://prove2.me/submissions/709f52a6-1be6-4d97-a3f9-592186d2ebec

import Definitions.hex_da.hex_09.Def_SatisficingTS_infoRatioTerm

open MeasureTheory ThompsonTutorial.InfoRatio SatisficingTS
open scoped ENNReal

private theorem weighted_cauchy_schwarz (α : ℝ) (d : ℕ → ℝ) (I : ℕ → ℝ≥0∞)
    (hG : ∑' t, ENNReal.ofReal (α ^ (2 * t)) * (ENNReal.ofReal (d t ^ 2) / I t) ≠ ⊤)
    (hI : ∑' t, I t ≠ ⊤) :
    Summable (fun t => α ^ t * d t) ∧
    (∑' t, α ^ t * d t) ≤
      Real.sqrt (∑' t, ENNReal.ofReal (α ^ (2 * t)) * (ENNReal.ofReal (d t ^ 2) / I t)).toReal *
        Real.sqrt (∑' t, I t).toReal := by
  let G (t : ℕ) := ENNReal.ofReal (α ^ (2 * t)) * (ENNReal.ofReal (d t ^ 2) / I t)
  let a (t : ℕ) := α ^ t * d t
  have hfG (t : ℕ) : G t ≠ ⊤ := ne_top_of_le_ne_top hG (ENNReal.le_tsum (f := G) t)
  have hfI (t : ℕ) : I t ≠ ⊤ := ne_top_of_le_ne_top hI (ENNReal.le_tsum (f := I) t)
  have point_eq (t : ℕ) : G t * I t = ENNReal.ofReal (a t ^ 2) := by
    have hweight : α ^ (2 * t) = (α ^ t) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    by_cases h0 : I t = 0
    · rw [h0, mul_zero]
      by_cases hw : α ^ t = 0
      · simp [a, hw]
      · have hd : d t = 0 := by
          by_contra hn
          have hs : ENNReal.ofReal (d t ^ 2) ≠ 0 :=
            ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hn))
          have hp : ENNReal.ofReal ((α ^ t) ^ 2) ≠ 0 :=
            ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hw))
          have h := hfG t
          dsimp only [G] at h
          rw [h0, hweight, ENNReal.div_zero hs, ENNReal.mul_top hp] at h
          exact h rfl
        simp [a, hd]
    · dsimp only [G]
      rw [mul_assoc, ENNReal.div_mul_cancel h0 (hfI t), hweight,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [a, mul_pow]
  have term (t : ℕ) : ‖a t‖ = Real.sqrt (G t).toReal * Real.sqrt (I t).toReal := by
    have h := congrArg ENNReal.toReal (point_eq t)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    rw [← Real.sqrt_mul ENNReal.toReal_nonneg, h, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  have hsumG : Summable (fun t => (G t).toReal) := ENNReal.summable_toReal hG
  have hsumI : Summable (fun t => (I t).toReal) := ENNReal.summable_toReal hI
  let bound := Real.sqrt (∑' t, G t).toReal * Real.sqrt (∑' t, I t).toReal
  have finite_bound (s : Finset ℕ) : ∑ t ∈ s, ‖a t‖ ≤ bound := by
    calc
      _ = ∑ t ∈ s, Real.sqrt (G t).toReal * Real.sqrt (I t).toReal := Finset.sum_congr rfl (fun t _ => term t)
      _ ≤ Real.sqrt (∑ t ∈ s, (G t).toReal) * Real.sqrt (∑ t ∈ s, (I t).toReal) :=
        Real.sum_sqrt_mul_sqrt_le s (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      _ ≤ bound := by
        have hGs := hsumG.sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg)
        have hIs := hsumI.sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg)
        rw [← ENNReal.tsum_toReal_eq hfG] at hGs
        rw [← ENNReal.tsum_toReal_eq hfI] at hIs
        exact mul_le_mul (Real.sqrt_le_sqrt hGs) (Real.sqrt_le_sqrt hIs) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have habs : Summable (fun t => ‖a t‖) := summable_of_sum_le (fun t => norm_nonneg _) finite_bound
  have ha : Summable a := habs.of_norm
  refine ⟨ha, ?_⟩
  exact (ha.tsum_le_tsum (fun t => by rw [Real.norm_eq_abs]; exact le_abs_self _) habs).trans
    (habs.tsum_le_of_sum_le finite_bound)

theorem solution
    {Ω Θ 𝒲 Ξ 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (W : ℕ → Ω → 𝒲) (ξ : Ω → Ξ) (g : 𝒜 → Θ → 𝒲 → 𝒴) (R : 𝒴 → ℝ)
    (ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜) (Ã : Ω → 𝒜) (α : ℝ)
    (hΓ : ∑' t, ENNReal.ofReal (α ^ (2 * t)) * infoRatioTerm P θ W ξ g R ψ Ã t ≠ ⊤)
    (hI : ∑' t, condMutualInfo P Ã (obs ψ g θ W ξ t) (hist ψ g θ W ξ t) ≠ ⊤) :
    Summable (fun t => α ^ t * (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
        - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P)) ∧
      ∑' t, α ^ t * (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
          - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P) ≤
        Real.sqrt (∑' t, ENNReal.ofReal (α ^ (2 * t)) * infoRatioTerm P θ W ξ g R ψ Ã t).toReal *
          Real.sqrt (∑' t, condMutualInfo P Ã (obs ψ g θ W ξ t) (hist ψ g θ W ξ t)).toReal :=
  weighted_cauchy_schwarz α
    (fun t => (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P)
      - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P)
    (fun t => condMutualInfo P Ã (obs ψ g θ W ξ t) (hist ψ g θ W ξ t)) hΓ hI
