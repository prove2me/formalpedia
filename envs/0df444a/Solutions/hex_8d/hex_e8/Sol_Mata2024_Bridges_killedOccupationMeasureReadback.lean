-- Prove2me | solution 1 for Mata2024.Bridges.killedOccupationMeasureReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:42:52.315968+00:00
-- url     : https://prove2.me/submissions/a47bde99-511e-48eb-b829-611f3615a0b9

import Theorems.hex_3b.hex_0f.Thm_Noba2021_Bridges_weightedKilledOccupationTest
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q : ℝ) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue)
    (H : ℝ→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < T ω
      then ENNReal.ofReal (Real.exp (-q*t))*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) = ∫⁻ y,H y ∂U := by
  let m := positiveTimeLebesgue
  haveI : SFinite m := by unfold m positiveTimeLebesgue; infer_instance
  let A (p : ℝ≥0×Ω) := X p.1 p.2
  let d (s : ℝ≥0) := ENNReal.ofReal (Real.exp (-q*(s:ℝ)))
  let S : Set (ℝ≥0×Ω) := {p | (p.1:ℝ≥0∞)<T p.2}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp measurable_fst) (hT.comp measurable_snd)
  have hd : Measurable d := by unfold d; fun_prop
  have hF (B : Set ℝ) (hB : MeasurableSet B) :
      U B=∫⁻ s,d s*P {ω | (s,ω)∈S ∧ A (s,ω)∈B} ∂m := hU B hB
  have hw := Noba2021.Bridges.weightedKilledOccupationTest P m U A hX S hS d hd hF H hH
  let f (p : ℝ≥0×Ω) := S.indicator (fun z => d z.1*H (A z)) p
  have hf : Measurable f := ((hd.comp measurable_fst).mul (hH.comp hX)).indicator hS
  have he (ω : Ω) : (∫⁻ s, f (s,ω) ∂m) =
      ∫⁻ t in Ici (0:ℝ),
        if (Real.toNNReal t:WithTop ℝ≥0) < T ω
        then ENNReal.ofReal (Real.exp (-q*t))*H (X (Real.toNNReal t) ω) else 0 ∂volume := by
    change (∫⁻ s,f (s,ω) ∂Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))=_
    have hm' : Measurable (fun s : ℝ≥0 => f (s,ω)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hm' measurable_real_toNNReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ici] with t ht
    have hh : (Real.toNNReal t:ℝ)=t := Real.coe_toNNReal _ ht
    unfold f
    rw [Set.indicator_apply]
    by_cases h : (t.toNNReal:WithTop ℝ≥0) < T ω
    · have h' : (t.toNNReal,ω)∈S := h
      rw [if_pos h',if_pos h]
      simp only [A,d,hh]
    · have h' : (t.toNNReal,ω)∉S := h
      rw [if_neg h',if_neg h]
  change (∫⁻ y,H y ∂U)=(∫⁻ s,∫⁻ ω,f (s,ω) ∂P ∂m) at hw
  have hswap : (∫⁻ s,∫⁻ ω,f (s,ω) ∂P ∂m)=(∫⁻ ω,∫⁻ s,f (s,ω) ∂m ∂P) :=
    lintegral_lintegral_swap (μ:=m) (ν:=P) (f:=fun s ω => f (s,ω)) hf.aemeasurable
  rw [hswap] at hw
  simp_rw [he] at hw
  exact hw.symm
