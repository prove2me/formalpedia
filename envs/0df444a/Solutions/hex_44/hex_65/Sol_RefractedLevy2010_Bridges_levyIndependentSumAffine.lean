-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyIndependentSumAffine
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:18:53.219768+00:00
-- url     : https://prove2.me/submissions/d45ce69a-610e-46a8-be63-20a8d42b6ea2

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_0f.hex_cb.Thm_RefractedLevy2010_Bridges_productIndependentFamilies

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (a b c : ℝ) :
    IsLevyProcess (fun t (ω : Ω × Ω') => a*X t ω.1+b*Y t ω.2+c*(t:ℝ)) (P.prod Q) := by
  let Z (t : ℝ≥0) (ω : Ω × Ω') := a*X t ω.1+b*Y t ω.2+c*(t:ℝ)
  change IsLevyProcess Z (P.prod Q)
  refine ⟨?_,?_,?_,?_⟩
  · funext ω
    simp [Z,hX.start_zero,hY.start_zero]
  · intro n t ht
    let A (i : Fin n) := increment X (t i.castSucc) (t i.succ)
    let B (i : Fin n) := increment Y (t i.castSucc) (t i.succ)
    have H := RefractedLevy2010.Bridges.productIndependentFamilies P Q A B
      (fun _ => (hXm _).sub (hXm _)) (fun _ => (hYm _).sub (hYm _))
      (hX.indep_increments n t ht) (hY.indep_increments n t ht)
    let f (i : Fin n) (v : ℝ × ℝ) := a*v.1+b*v.2+c*((t i.succ:ℝ)-(t i.castSucc:ℝ))
    have hf (i : Fin n) : Measurable (f i) := by dsimp [f]; fun_prop
    have hEq : (fun i : Fin n => f i ∘ (fun ω : Ω × Ω' => (A i ω.1,B i ω.2))) =
      fun i => increment Z (t i.castSucc) (t i.succ) := by
      funext i ω
      dsimp [f,A,B,Z,increment]
      ring
    rw [← hEq]
    exact H.comp f hf
  · intro s t
    let A₁ := increment X s (s+t)
    let A₂ := increment X 0 t
    let B₁ := increment Y s (s+t)
    let B₂ := increment Y 0 t
    let U (ω : Ω × Ω') := (A₁ ω.1,B₁ ω.2)
    let V (ω : Ω × Ω') := (A₂ ω.1,B₂ ω.2)
    have hA₁ : Measurable A₁ := (hXm _).sub (hXm _)
    have hA₂ : Measurable A₂ := (hXm _).sub (hXm _)
    have hB₁ : Measurable B₁ := (hYm _).sub (hYm _)
    have hB₂ : Measurable B₂ := (hYm _).sub (hYm _)
    have H : IdentDistrib U V (P.prod Q) (P.prod Q) := by
      refine ⟨((hA₁.comp measurable_fst).prodMk (hB₁.comp measurable_snd)).aemeasurable,
        ((hA₂.comp measurable_fst).prodMk (hB₂.comp measurable_snd)).aemeasurable,?_⟩
      change (P.prod Q).map (Prod.map A₁ B₁) = (P.prod Q).map (Prod.map A₂ B₂)
      rw [← Measure.map_prod_map P Q hA₁ hB₁,← Measure.map_prod_map P Q hA₂ hB₂]
      rw [(hX.stationary_increments s t).map_eq,(hY.stationary_increments s t).map_eq]
    let f (v : ℝ × ℝ) := a*v.1+b*v.2+c*(t:ℝ)
    have hfm : Measurable f := by dsimp [f]; fun_prop
    have hLeft : f ∘ U = increment Z s (s+t) := by
      funext ω
      simp only [Function.comp_apply,f,U,A₁,Z,increment,B₁,NNReal.coe_add]
      ring
    have hRight : f ∘ V = increment Z 0 t := by
      funext ω
      simp only [Function.comp_apply,f,V,A₂,Z,increment,B₂,NNReal.coe_zero]
      ring
    simpa only [hLeft,hRight] using H.comp hfm
  · have hXC := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae (hX.cadlag_ae)
    have hYC := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae (hY.cadlag_ae)
    filter_upwards [hXC,hYC] with ω hx hy
    intro t
    have hcont : Continuous (fun r : ℝ≥0 => c*(r:ℝ)) := continuous_const.mul continuous_subtype_val
    refine ⟨(((continuousWithinAt_const.mul (hx t).1).add
      (continuousWithinAt_const.mul (hy t).1)).add hcont.continuousWithinAt),?_⟩
    obtain ⟨u,hu⟩ := (hx t).2
    obtain ⟨v,hv⟩ := (hy t).2
    exact ⟨a*u+b*v+c*(t:ℝ),((tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hv)).add
      (hcont.continuousWithinAt : ContinuousWithinAt (fun r : ℝ≥0 => c*(r:ℝ)) (Iio t) t).tendsto⟩
