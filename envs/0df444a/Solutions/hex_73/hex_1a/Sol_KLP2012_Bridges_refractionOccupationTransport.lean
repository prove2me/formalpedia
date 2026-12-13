-- Prove2me | solution 1 for KLP2012.Bridges.refractionOccupationTransport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:34:56.975405+00:00
-- url     : https://prove2.me/submissions/b4d56cc0-463c-4653-ab79-a439c5735ea6

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_9c.hex_a5.Thm_KLP2012_Bridges_refractionRightContinuousPassage
open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ}
    (f : Ω' → Ω) (hf : MeasurePreserving f Q P)
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hm : Measurable (Function.uncurry U))
    (hC : ∀ ω t, ContinuousWithinAt (fun s=>U s ω) (Ici t) t)
    (V : ℝ≥0 → Ω' → ℝ) (hV : ∀ᵐ ω ∂Q,∀ t : ℝ≥0,V t ω=U t (f ω))
    (q b : ℝ) :
    occupation Q V q (lower V 0) (Ioi b)=occupation P U q (lower U 0) (Ioi b) := by
  classical
  let T := lower U 0
  let F (p : Ω × ℝ) := if U p.2.toNNReal p.1 ∈ Ioi b ∧ ENNReal.ofReal p.2<T p.1
    then ENNReal.ofReal (Real.exp (-q*p.2)) else 0
  have hT : Measurable T := by
    have hA : Adapted 𝓕.rightCont U := fun t=>(hU t).mono (𝓕.le_rightCont t) le_rfl
    have hTs := (KLP2012.Bridges.refractionRightContinuousPassage 𝓕.rightCont U hA hC 0).2
    exact hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hM : Measurable F := by
    have hU' : Measurable (fun p : Ω × ℝ=>U p.2.toNNReal p.1) :=
      hm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    have hS : MeasurableSet {p : Ω × ℝ | U p.2.toNNReal p.1 ∈ Ioi b ∧ ENNReal.ofReal p.2 < T p.1} :=
      (measurableSet_lt (measurable_const (a:=b)) hU').inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst))
    exact (ENNReal.measurable_ofReal.comp (measurable_snd.const_mul (-q)).exp).ite hS measurable_const
  have hQ : Measurable (fun ω=>∫⁻ t in Ioi (0:ℝ),F (ω,t)) := hM.lintegral_prod_right'
  have hPath : ∀ᵐ ω ∂Q,lower V 0 ω=T (f ω) := by
    filter_upwards [hV] with ω hω
    simp only [T,lower,hω]
  have hEq : (∫⁻ ω,∫⁻ t in Ioi (0:ℝ), F (f ω,t) ∂volume ∂Q)=
      occupation P U q (lower U 0) (Ioi b) := by
    change (∫⁻ ω,(fun ω'=>∫⁻ t in Ioi (0:ℝ),F (ω',t)) (f ω) ∂Q)=_
    rw [← lintegral_map hQ hf.measurable,hf.map_eq]
    rfl
  rw [← hEq]
  apply lintegral_congr_ae
  filter_upwards [hV,hPath] with ω hω hTω
  simp only [occupation,hω,hTω,F]
