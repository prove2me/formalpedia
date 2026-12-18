-- Prove2me | solution 1 for MultiunitProphetEVT.tail_integrable_of_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:02.010601+00:00
-- url     : https://prove2.me/submissions/1f2d78d7-cfa8-4eb4-af14-50d2e6867782

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

/-- Finite mean implies integrability of the tail on every half-line. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) : IntegrableOn (tailF μ) (Ioi c) := by
  set f : ℝ → ℝ := fun x => max (x - c) 0 with hf
  have hint : Integrable f μ := (hmean.sub (integrable_const c)).pos_part
  have key := lintegral_eq_lintegral_meas_lt μ
    (Eventually.of_forall fun x => le_max_right _ _ : 0 ≤ᵐ[μ] f) hint.aemeasurable
  have hfin : ∫⁻ t in Ioi 0, μ {a | t < f a} < ⊤ := by rw [← key]; exact hint.lintegral_lt_top
  have hset : ∀ t : ℝ, 0 < t → {a : ℝ | t < f a} = Ioi (t + c) := by
    intro t ht
    ext a
    simp only [hf, mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h
      rcases le_total (a - c) 0 with h' | h'
      · rw [max_eq_right h'] at h; linarith
      · rw [max_eq_left h'] at h; linarith
    · intro h
      rw [max_eq_left (by linarith)]; linarith
  have htail : ∀ y : ℝ, μ.real (Ioi y) = tailF μ y := by
    intro y
    rw [tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have heq : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < f a} = ENNReal.ofReal (tailF μ (t + c)) := by
    intro t ht
    rw [hset t ht, ← htail, ofReal_measureReal]
  have hmeas : Measurable (tailF μ) := by
    have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
    unfold tailF; exact measurable_const.sub this
  have hnn : ∀ y, 0 ≤ tailF μ y := fun y => by unfold tailF; linarith [cdf_le_one μ y]
  have hshift : IntegrableOn (fun t => tailF μ (t + c)) (Ioi 0) := by
    refine ⟨(hmeas.comp (measurable_add_const c)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => hnn _)]
    rw [← setLIntegral_congr_fun measurableSet_Ioi heq]
    exact hfin
  have h3 : (fun x : ℝ => x + c) ⁻¹' Ioi c = Ioi 0 := by ext x; simp
  have := (measurePreserving_add_right (volume : Measure ℝ) c).integrableOn_comp_preimage
    (measurableEmbedding_addRight c) (f := tailF μ) (s := Ioi c)
  rw [h3] at this
  exact this.mp hshift

