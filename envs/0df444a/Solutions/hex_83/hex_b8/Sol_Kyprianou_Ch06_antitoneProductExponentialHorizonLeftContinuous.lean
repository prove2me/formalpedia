-- Prove2me | solution 1 for Kyprianou.Ch06.antitoneProductExponentialHorizonLeftContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:07:28.832422+00:00
-- url     : https://prove2.me/submissions/6f5cdc5a-9db6-4324-a4f8-6de2687c1416

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A jointly measurable antitone process is left-continuous at an independent exponential time almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (R : Omega × NNReal → ℝ) (hR : Measurable R)
    (hAnti : ∀ᵐ w ∂P, Antitone (fun t => R (w,t)))
    (p : ℝ) (hp : 0 < p) :
    ∀ᵐ z : Omega × ℝ ∂P.prod (expMeasure p),
      0 < z.2.toNNReal ∧
      ContinuousWithinAt (fun t => R (z.1,t)) (Iio z.2.toNNReal) z.2.toNNReal := by
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let G (z : Omega × ℝ) : Prop := 0 < z.2 ∧
    ∀ a : ℚ, R (z.1,z.2.toNNReal) < (a:ℝ) →
      ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < z.2 ∧ R (z.1,(q:ℝ).toNNReal) < (a:ℝ)
  have hG : MeasurableSet {z | G z} := by
    let B (a : ℚ) : Set (Omega × ℝ) :=
      {z | R (z.1,z.2.toNNReal) < (a:ℝ)}
    let C (a q : ℚ) : Set (Omega × ℝ) :=
      {z | 0 < (q:ℝ) ∧ (q:ℝ) < z.2 ∧ R (z.1,(q:ℝ).toNNReal) < (a:ℝ)}
    have hB (a : ℚ) : MeasurableSet (B a) :=
      measurableSet_lt (hR.comp (measurable_fst.prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))) measurable_const
    have hC (a q : ℚ) : MeasurableSet (C a q) := by
      by_cases hq : 0 < (q:ℝ)
      · simp only [C,hq,true_and]
        exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt (hR.comp (measurable_fst.prodMk measurable_const)) measurable_const)
      · have he : C a q = ∅ := by
          ext z
          change (0 < (q:ℝ) ∧ _ ∧ _) ↔ False
          exact iff_of_false (fun h => hq h.1) (by simp)
        rw [he]; exact MeasurableSet.empty
    have he : {z | G z} = {z : Omega × ℝ | 0 < z.2} ∩
        ⋂ a : ℚ, ((B a)ᶜ ∪ ⋃ q : ℚ, C a q) := by
      ext z
      simp only [G,B,C,mem_ofPred_eq,mem_inter_iff,mem_iInter,
        mem_union,mem_compl_iff,mem_iUnion]
      constructor
      · rintro ⟨hz,h⟩
        exact ⟨hz,fun a => or_iff_not_imp_left.mpr (fun ha => h a (not_not.mp ha))⟩
      · rintro ⟨hz,h⟩
        exact ⟨hz,fun a ha => (h a).resolve_left (not_not_intro ha)⟩
    rw [he]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (MeasurableSet.iInter fun a => (hB a).compl.union (MeasurableSet.iUnion (hC a)))
  have hQpos : ∀ᵐ y ∂Q, 0 < y := by
    apply (ae_iff_measure_eq (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))).nullMeasurableSet).mpr
    rw [measure_univ]
    change Q (Ioi (0:ℝ)) = 1
    simpa [Q] using AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real p 0 hp le_rfl
  have hAE : ∀ᵐ z ∂P.prod Q, G z := by
    apply (Measure.ae_prod_iff_ae_ae hG).mpr
    filter_upwards [hAnti] with w hw
    let g (y : ℝ) := R (w,y.toNNReal)
    have hanti : Antitone g := fun a b hab => hw (Real.toNNReal_mono hab)
    have hcount := hanti.countable_not_continuousAt
    have hnull : Q {y | ¬ ContinuousAt g y} = 0 := by
      change volume.withDensity (exponentialPDF p) {y | ¬ ContinuousAt g y} = 0
      rw [withDensity_apply _ hcount.measurableSet]
      rw [Measure.restrict_eq_zero.mpr (hcount.measure_zero volume),lintegral_zero_measure]
    have hc : ∀ᵐ y ∂Q, ContinuousAt g y := ae_iff.mpr hnull
    filter_upwards [hQpos,hc] with y hy hc
    refine ⟨hy,?_⟩
    intro a ha
    have he : ∀ᶠ r : ℝ in nhds y, g r < (a:ℝ) :=
      hc (eventually_lt_nhds ha)
    obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhds_iff.mp he
    obtain ⟨q,hq,hqy⟩ := exists_rat_btwn (show max 0 (y-eps) < y from max_lt hy (by linarith))
    refine ⟨q,(le_max_left _ _).trans_lt hq,hqy,hsub ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hqy)]
    linarith [le_max_right (0:ℝ) (y-eps)]
  filter_upwards [hAE,Measure.quasiMeasurePreserving_fst.tendsto_ae hAnti] with z hz ha
  refine ⟨Real.toNNReal_pos.mpr hz.1,?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a h
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h.trans_le (ha (le_of_lt hu))
  · intro a h
    obtain ⟨b,hb,hba⟩ := exists_rat_btwn h
    obtain ⟨q,hq,hqt,hqr⟩ := hz.2 b hb
    have hlt : (q:ℝ).toNNReal < z.2.toNNReal := by
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ hq.le,Real.coe_toNNReal _ hz.1.le]
      exact hqt
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hlt)] with u hu
    exact (ha hu.le).trans_lt (hqr.trans hba)
