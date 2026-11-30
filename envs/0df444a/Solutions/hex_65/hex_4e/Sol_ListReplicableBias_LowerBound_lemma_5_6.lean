-- Prove2me | solution 1 for ListReplicableBias.LowerBound.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:51.931053+00:00
-- url     : https://prove2.me/submissions/b28f716c-4e95-452a-ad86-8de7491d5745

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_f9.hex_0d.Thm_ListReplicableBias_LowerBound_lemma_B_2
import Theorems.hex_ff.hex_63.Thm_ListReplicableBias_LowerBound_transcriptLaw_isProbabilityMeasure

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

namespace FI56

theorem pathWeight_measurable {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ) :
    Measurable (fun z : A.Ω × (Fin N → Bool) => ENNReal.ofReal (pathWeight A p z)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  refine measurable_from_prod_countable_left fun x => ?_
  simp only [pathWeight]
  refine Finset.measurable_prod _ fun t _ => ?_
  exact (measurable_of_finite (fun c : Fin d => bernMass (p c) (x t))).comp
    (A.choose_measurable t (historyPrefix x t))

theorem pathWeight_pos {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ)
    (hp : p ∈ cube d (1 / 4) (3 / 4)) (z : A.Ω × (Fin N → Bool)) : 0 < pathWeight A p z := by
  simp only [pathWeight]
  refine Finset.prod_pos fun t _ => ?_
  have := hp (A.choose t z.1 (historyPrefix z.2 t))
  unfold bernMass; split_ifs <;> linarith [this.1, this.2]

theorem cube_sub {d : ℕ} (p : Fin d → ℝ) (hp : p ∈ cube d (1 / 4) (3 / 4)) : p ∈ cube d 0 1 :=
  fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩

/-- Cauchy–Schwarz form of the change of measure, in ℝ≥0∞. -/
theorem sq_le {d N : ℕ} (A : SamplingAlgorithm d N)
    (p q : Fin d → ℝ) (hp : p ∈ cube d (1 / 4) (3 / 4)) (hq : q ∈ cube d 0 1)
    (E : Set (A.Ω × (Fin N → Bool))) (hE : MeasurableSet E) :
    (transcriptLaw A q E) ^ 2 ≤ transcriptLaw A p E *
      ∫⁻ z, ((transcriptLaw A q).rnDeriv (transcriptLaw A p) z) ^ 2 ∂(transcriptLaw A p) := by
  have := transcriptLaw_isProbabilityMeasure A p (cube_sub p hp)
  have := transcriptLaw_isProbabilityMeasure A q hq
  set P := transcriptLaw A p
  set Q := transcriptLaw A q
  have hQP : Q ≪ P := by
    refine (withDensity_absolutelyContinuous _ _).trans ?_
    refine withDensity_absolutelyContinuous' (pathWeight_measurable A p).aemeasurable ?_
    exact Filter.Eventually.of_forall fun z =>
      (ENNReal.ofReal_pos.2 (pathWeight_pos A p hp z)).ne'
  have hQE : Q E = ∫⁻ z, (E.indicator 1 z) * Q.rnDeriv P z ∂P := by
    rw [← Measure.setLIntegral_rnDeriv hQP E, ← lintegral_indicator hE]
    congr 1; funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have hmeasI : AEMeasurable (E.indicator (1 : A.Ω × (Fin N → Bool) → ℝ≥0∞)) P :=
    (measurable_one.indicator hE).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hmeasI
    (Measure.measurable_rnDeriv Q P).aemeasurable
  have hI : ∫⁻ z, (E.indicator (1 : A.Ω × (Fin N → Bool) → ℝ≥0∞) z) ^ (2 : ℝ) ∂P = P E := by
    rw [← lintegral_indicator_one hE]
    congr 1; funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have hR : ∫⁻ z, (Q.rnDeriv P z) ^ (2 : ℝ) ∂P = ∫⁻ z, (Q.rnDeriv P z) ^ 2 ∂P := by
    congr 1; funext z; exact ENNReal.rpow_two _
  rw [hI, hR] at hH
  rw [hQE]
  calc (∫⁻ z, E.indicator 1 z * Q.rnDeriv P z ∂P) ^ 2
      ≤ ((P E) ^ (1 / (2:ℝ)) * (∫⁻ z, (Q.rnDeriv P z) ^ 2 ∂P) ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ (zero_le) hH 2
    _ = P E * ∫⁻ z, (Q.rnDeriv P z) ^ 2 ∂P := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

end FI56

theorem solution {d N : ℕ} (A : SamplingAlgorithm d N)
    (p q : Fin d → ℝ) (hp : p ∈ cube d (1 / 4) (3 / 4))
    (hq : q ∈ cube d 0 1) (E : Set (A.Ω × (Fin N → Bool)))
    (hE : MeasurableSet E) :
    (transcriptLaw A q E).toReal ^ 2 *
        Real.exp (-((16 / 3 : ℝ) * (N : ℝ) * ‖p - q‖ ^ 2)) ≤
      (transcriptLaw A p E).toReal ∧
    (∀ r : ℝ, ‖p - q‖ ≤ r →
      (transcriptLaw A q E).toReal ^ 2 *
          Real.exp (-((16 / 3 : ℝ) * (N : ℝ) * r ^ 2)) ≤
        (transcriptLaw A p E).toReal) := by
  have := transcriptLaw_isProbabilityMeasure A p (FI56.cube_sub p hp)
  have := transcriptLaw_isProbabilityMeasure A q hq
  have hB := lemma_B_2 A p q hp hq
  have hS := FI56.sq_le A p q hp hq E hE
  set K := Real.exp ((16 / 3 : ℝ) * (N : ℝ) * ‖p - q‖ ^ 2) with hK
  have hS' : (transcriptLaw A q E) ^ 2 ≤ transcriptLaw A p E * ENNReal.ofReal K :=
    hS.trans (by gcongr)
  have hreal : (transcriptLaw A q E).toReal ^ 2 ≤ (transcriptLaw A p E).toReal * K := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hS'
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have main : (transcriptLaw A q E).toReal ^ 2 *
        Real.exp (-((16 / 3 : ℝ) * (N : ℝ) * ‖p - q‖ ^ 2)) ≤ (transcriptLaw A p E).toReal := by
    rw [Real.exp_neg, ← hK, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hreal
  refine ⟨main, fun r hr => le_trans ?_ main⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  have : ‖p - q‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hr 2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith
