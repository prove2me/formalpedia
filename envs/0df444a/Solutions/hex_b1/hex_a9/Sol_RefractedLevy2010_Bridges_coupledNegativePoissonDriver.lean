-- Prove2me | solution 1 for RefractedLevy2010.Bridges.coupledNegativePoissonDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:04.359737+00:00
-- url     : https://prove2.me/submissions/2827993e-8f36-417e-9807-e6f4868f7e24

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_ae.hex_00.Thm_RefractedLevy2010_Bridges_negativePoissonDiffusionLaw
import Theorems.hex_8c.hex_55.Thm_RefractedLevy2010_Bridges_levyProcessTransferPathLaw
import Theorems.hex_e2.hex_e3.Thm_RefractedLevy2010_Bridges_rightContinuousAntitoneFromRationals

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (Y : ℝ≥0 → Ω' → ℝ)
    (v σ : ℝ) (hv : 0 < v) (hσ : 0≤σ)
    (hYc : ∀ᵐ ω ∂Q, IsCadlag (fun t => Y t ω))
    (hY : IdentDistrib (fun ω (t : ℝ≥0) => (N ω (v^2*(t:ℝ))-v^2*(t:ℝ))/v)
      (fun ω t => Y t ω) P Q) :
    ∃ Z : ℝ≥0 → Ω' → ℝ, IsLevyProcess Z Q ∧ (∀ t,Measurable (Z t)) ∧
      (∀ᵐ ω ∂Q,∀ t,Z t ω= -σ*Y t ω) ∧
      (∀ᵐ ω ∂Q, Antitone (fun t => Z t ω-σ*v*(t:ℝ))) ∧
      ∀ t θ, Integrable (fun ω => Real.exp (θ*Z t ω)) Q ∧
        (∫ ω,Real.exp (θ*Z t ω) ∂Q)
        = Real.exp ((t:ℝ)*(v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ))) := by
  classical
  let X (t : ℝ≥0) (ω : Ω) := σ*v*(t:ℝ)-(σ/v)*N ω (v^2*(t:ℝ))
  let A (p : ℝ≥0 → ℝ) (t : ℝ≥0) := -σ*p t
  have hAm : Measurable A := measurable_pi_lambda _ fun t => (measurable_pi_apply t).const_mul _
  have hAD : IdentDistrib (fun ω t => X t ω) (fun ω t => -σ*Y t ω) P Q := by
    have H := hY.comp hAm
    have h : A ∘ (fun ω (t : ℝ≥0) => (N ω (v^2*(t:ℝ))-v^2*(t:ℝ))/v) = fun ω t => X t ω := by
      funext ω t
      dsimp only [Function.comp_apply,A,X]
      field_simp
      ring
    rw [h] at H
    exact H
  let U : Ω' → ℝ≥0 → ℝ := hAD.aemeasurable_snd.mk (fun ω t => -σ*Y t ω)
  have hUm : Measurable U := hAD.aemeasurable_snd.measurable_mk
  have hUE : U =ᵐ[Q] (fun ω t => -σ*Y t ω) := hAD.aemeasurable_snd.ae_eq_mk.symm
  have hUlaw : IdentDistrib (fun ω t => X t ω) U P Q :=
    hAD.trans (IdentDistrib.of_ae_eq hAD.aemeasurable_snd hUE.symm)
  have h0 : ∀ᵐ ω ∂Q, U ω 0=0 := by
    apply hUlaw.ae_snd (measurableSet_eq_fun (measurable_pi_apply (0:ℝ≥0)) measurable_const)
    exact .of_forall fun ω => by simp [X,hN.zero]
  let Z (t : ℝ≥0) (ω : Ω') := if U ω 0=0 then U ω t else 0
  have hZ0 : Z 0 = fun _ => 0 := by funext ω; dsimp [Z]; split_ifs <;> first | assumption | rfl
  have hZm (t : ℝ≥0) : Measurable (Z t) :=
    ((measurable_pi_apply t).comp hUm).ite
      (measurableSet_eq_fun ((measurable_pi_apply (0:ℝ≥0)).comp hUm) measurable_const) measurable_const
  have hZU : (fun ω t => Z t ω) =ᵐ[Q] U := h0.mono fun ω h => funext fun t => if_pos h
  have hE : ∀ᵐ ω ∂Q,∀ t,Z t ω= -σ*Y t ω :=
    (hZU.trans hUE).mono fun ω h t => congrFun h t
  have hZlaw : IdentDistrib (fun ω t => X t ω) (fun ω t => Z t ω) P Q :=
    hUlaw.trans (IdentDistrib.of_ae_eq hUlaw.aemeasurable_snd hZU.symm)
  have hZc : ∀ᵐ ω ∂Q, IsCadlag (fun t => Z t ω) := by
    filter_upwards [hYc,hE] with ω hy he
    intro t
    simp_rw [he]
    obtain ⟨l,hl⟩ := (hy t).2
    exact ⟨continuousWithinAt_const.mul (hy t).1,⟨_,tendsto_const_nhds.mul hl⟩⟩
  have hr (r s : ℚ) : ∀ᵐ ω ∂Q,0 ≤ r → r ≤ s →
      Z (s:ℝ).toNNReal ω-σ*v*((s:ℝ).toNNReal:ℝ) ≤ Z (r:ℝ).toNNReal ω-σ*v*((r:ℝ).toNNReal:ℝ) := by
    by_cases h : 0 ≤ r ∧ r ≤ s
    · have hm (u : ℚ) : Measurable (fun p : ℝ≥0 → ℝ => p (u:ℝ).toNNReal - σ*v*((u:ℝ).toNNReal:ℝ)) :=
        (measurable_pi_apply (u:ℝ).toNNReal).sub_const _
      have H := hZlaw.ae_snd (measurableSet_le (hm s) (hm r))
        (.of_forall fun ω => by
          dsimp [X]
          have hh := hN.mono ω (show v^2*((r:ℝ).toNNReal:ℝ)∈Ici 0 from by apply mem_Ici.mpr; positivity)
            (show v^2*((s:ℝ).toNNReal:ℝ)∈Ici 0 from by apply mem_Ici.mpr; positivity)
            (mul_le_mul_of_nonneg_left
              (NNReal.coe_le_coe.mpr (Real.toNNReal_mono (by exact_mod_cast h.2))) (sq_nonneg v))
          change σ*v*((s:ℝ).toNNReal:ℝ)-(σ/v)*N ω (v^2*((s:ℝ).toNNReal:ℝ))-σ*v*((s:ℝ).toNNReal:ℝ) ≤
            σ*v*((r:ℝ).toNNReal:ℝ)-(σ/v)*N ω (v^2*((r:ℝ).toNNReal:ℝ))-σ*v*((r:ℝ).toNNReal:ℝ)
          linarith only [mul_le_mul_of_nonneg_left hh (div_nonneg hσ hv.le)])
      exact H.mono fun ω h _ _ => h
    · exact .of_forall fun ω hr hs => (h ⟨hr,hs⟩).elim
  obtain ⟨hX,hXm,hExp⟩ := Bridges.negativePoissonDiffusionLaw P N hN v σ hv
  refine ⟨Z,Bridges.levyProcessTransferPathLaw P Q X Z hX hZ0 hZc hZlaw,hZm,hE,?_,?_⟩
  · filter_upwards [hZc,ae_all_iff.mpr (fun r : ℚ => ae_all_iff.mpr (hr r))] with ω hw hQ
    apply Bridges.rightContinuousAntitoneFromRationals _ _ hQ
    intro t
    exact (hw t).1.sub ((continuous_const.mul continuous_subtype_val).continuousWithinAt)
  · intro t θ
    have hExpD := hZlaw.comp (((measurable_pi_apply t).const_mul θ).exp)
    exact ⟨hExpD.integrable_snd (hExp t θ).1,hExpD.integral_eq.symm.trans (hExp t θ).2⟩
