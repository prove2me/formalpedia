-- Prove2me | solution 1 for KLP2012.Bridges.refractionRateOccupationBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:34:57.026273+00:00
-- url     : https://prove2.me/submissions/c200947e-192d-48e0-928f-74b95a2f2ed4

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_9c.hex_a5.Thm_KLP2012_Bridges_refractionRightContinuousPassage
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b x : ℝ) (hq : 0<q) (hδ : 0≤δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : RefractionSolution X δ b x U) :
    ENNReal.ofReal (strategyValue X q x δ (refractionRate b δ U)) =
       ENNReal.ofReal δ * RefractedLevy2010.occupation P U q (RefractedLevy2010.lower U 0) (Ioi b) ∧
    0 ≤ strategyValue X q x δ (refractionRate b δ U) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let T := RefractedLevy2010.lower U 0
  let ell := refractionRate b δ U
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let E (t : ℝ) := Real.exp (-q*t)
  let F (ω : Ω) (t : ℝ) := if U t.toNNReal ω∈Ioi b ∧ ENNReal.ofReal t<T ω
    then E t else 0
  let J (ω : Ω) := ∫ t,F ω t ∂μ
  have hT : Measurable T := by
    have hA : Adapted 𝓕.rightCont U := fun t=>(hU.1 t).mono (𝓕.le_rightCont t) le_rfl
    have hTs := (KLP2012.Bridges.refractionRightContinuousPassage 𝓕.rightCont U hA hU.2.2.1 0).2
    exact hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hMe : Measurable (Function.uncurry F) := by
    have hM : Measurable (fun p : Ω × ℝ=>U p.2.toNNReal p.1) :=
      hU.2.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    have hS : MeasurableSet {p : Ω × ℝ | U p.2.toNNReal p.1 ∈ Ioi b ∧ ENNReal.ofReal p.2 < T p.1} :=
      (measurableSet_lt (measurable_const (a:=b)) hM).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst))
    exact (((measurable_snd.const_mul (-q)).exp).ite hS measurable_const)
  have iE : Integrable E μ := integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have hF (ω : Ω) (t : ℝ) : 0≤F ω t ∧ F ω t≤E t := by
    dsimp only [F]
    split
    · exact ⟨Real.exp_nonneg _,le_rfl⟩
    · exact ⟨le_rfl,Real.exp_nonneg _⟩
  have iF (ω : Ω) : Integrable (F ω) μ := by
    apply iE.mono' ((hMe.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun t=>by
      change ‖F ω t‖≤E t
      rw [Real.norm_of_nonneg (hF ω t).1]
      exact (hF ω t).2
  have jm : StronglyMeasurable J := hMe.stronglyMeasurable.integral_prod_right'
  have jNon (ω : Ω) : 0≤J ω := integral_nonneg fun t=>(hF ω t).1
  have iJ : Integrable J P := by
    apply (integrable_const ((∫ t,E t ∂μ)) : Integrable (fun _ : Ω=>∫ t,E t ∂μ) P).mono' jm.aestronglyMeasurable
    exact Eventually.of_forall fun ω=>by
      rw [Real.norm_of_nonneg (jNon ω)]
      exact integral_mono (iF ω) iE (fun t => (hF ω t).2)
  have hPath : ∀ᵐ ω ∂P,∀ t : ℝ≥0,KLP2012.riskProcess X x ell t ω=U t ω := by
    filter_upwards [hU.2.2.2] with ω hω
    intro t
    unfold KLP2012.riskProcess cumulative
    rw [hω t]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [ell,refractionRate]
    by_cases H : b<U s.toNNReal ω <;> simp [H]
  have hR : ∀ᵐ ω ∂P,KLP2012.ruinTime X x ell ω=T ω := by
    filter_upwards [hPath] with ω hp
    simp only [KLP2012.ruinTime,T,RefractedLevy2010.lower,hp]
  have hV : strategyValue X q x δ ell=δ*(∫ ω,J ω ∂P) := by
    unfold strategyValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hR] with ω hω
    rw [hω]
    let A := {t : ℝ | ENNReal.ofReal t<T ω}
    have hA : MeasurableSet A := measurableSet_lt ENNReal.measurable_ofReal measurable_const
    rw [show {t : ℝ | 0≤t ∧ ENNReal.ofReal t<T ω}=A ∩ Ici 0 by ext t; simp [A,and_comm,mem_Ici],
      ← Measure.restrict_restrict hA,← integral_indicator hA,integral_Ici_eq_integral_Ioi,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    by_cases he : U t.toNNReal ω∈Ioi b <;> by_cases ht' : ENNReal.ofReal t<T ω <;>
      simp [A,he,ht',F,ell,refractionRate,E,mem_Ioi,mul_comm]
  have hO : ENNReal.ofReal (∫ ω,J ω ∂P)=RefractedLevy2010.occupation P U q T (Ioi b) := by
    rw [ofReal_integral_eq_lintegral_ofReal iJ (Eventually.of_forall jNon)]
    unfold RefractedLevy2010.occupation
    apply lintegral_congr
    intro ω
    dsimp only [J]
    rw [ofReal_integral_eq_lintegral_ofReal (iF ω) (Eventually.of_forall fun t=>(hF ω t).1)]
    apply lintegral_congr
    intro t
    by_cases ht : b < U t.toNNReal ω ∧ ENNReal.ofReal t<T ω <;> simp [F,mem_Ioi,ht,E]
  change ENNReal.ofReal (strategyValue X q x δ ell) =
    _ * RefractedLevy2010.occupation P U q T (Ioi b) ∧ 0 ≤ strategyValue X q x δ ell
  rw [hV,ENNReal.ofReal_mul hδ,hO]
  exact ⟨rfl,mul_nonneg hδ (integral_nonneg jNon)⟩
