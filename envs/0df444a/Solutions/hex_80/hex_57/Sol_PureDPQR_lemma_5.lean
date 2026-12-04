-- Prove2me | solution 1 for PureDPQR.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:22:46.934156+00:00
-- url     : https://prove2.me/submissions/494ee39a-3305-476c-98f9-b071ce130d77

import Mathlib
import Definitions.hex_a3.hex_67.Def_PureDPQR_IsDP

open MeasureTheory ProbabilityTheory

theorem solution {O O' : Type*} [MeasurableSpace O] [MeasurableSpace O'] (N d : ℕ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (M : (Fin d → ℕ) → Measure O)
    [∀ h, IsProbabilityMeasure (M h)] (g : Kernel O O') [IsMarkovKernel g]
    (hM : PureDPQR.IsDP N d M ε δ) :
    PureDPQR.IsDP N d (fun h => (M h).bind g) ε δ := by
  intro h hh h' hh' hadj F hF
  set f : O → ℝ := fun o => (g o F).toReal with hf_def
  have hfm : Measurable f := (Kernel.measurable_coe g hF).ennreal_toReal
  have hf1 : ∀ o, f o ≤ 1 := fun o => by
    simp only [hf_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hfnn : ∀ o, 0 ≤ f o := fun o => ENNReal.toReal_nonneg
  have hbind : ∀ μ : Measure O, μ.bind g F = ∫⁻ o, ENNReal.ofReal (f o) ∂μ := by
    intro μ
    rw [Measure.bind_apply hF (Kernel.aemeasurable g)]
    refine lintegral_congr fun o => ?_
    simp [hf_def, ENNReal.ofReal_toReal (measure_ne_top (g o) F)]
  have hlc : ∀ μ : Measure O, ∫⁻ o, ENNReal.ofReal (f o) ∂μ =
      ∫⁻ t in Set.Ioi 0, μ {a | t < f a} := fun μ =>
    lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hfnn) hfm.aemeasurable
  have hset : ∀ t : ℝ, MeasurableSet {a | t < f a} := fun t => measurableSet_lt measurable_const hfm
  have hanti : ∀ μ : Measure O, Measurable fun t : ℝ => μ {a | t < f a} := by
    intro μ
    refine Antitone.measurable fun s t hst => measure_mono fun a ha => ?_
    exact lt_of_le_of_lt hst ha
  simp only [hbind, hlc]
  calc ∫⁻ t in Set.Ioi 0, M h {a | t < f a}
      ≤ ∫⁻ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp ε) * M h' {a | t < f a} +
          (Set.Iic (1:ℝ)).indicator (fun _ => ENNReal.ofReal δ) t) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
        by_cases ht : t ≤ 1
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 ht)]
          exact hM h hh h' hh' hadj _ (hset t)
        · have : {a | t < f a} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun a ha => ?_
            exact ht (le_trans (le_of_lt ha) (hf1 a))
          simp [this]
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, M h' {a | t < f a}) +
          ENNReal.ofReal δ := by
        rw [lintegral_add_left ((hanti _).const_mul _), lintegral_const_mul _ (hanti _),
          lintegral_indicator measurableSet_Iic, setLIntegral_const,
          Measure.restrict_apply measurableSet_Iic]
        congr 1
        rw [Set.Iic_inter_Ioi, Real.volume_Ioc]
        simp
