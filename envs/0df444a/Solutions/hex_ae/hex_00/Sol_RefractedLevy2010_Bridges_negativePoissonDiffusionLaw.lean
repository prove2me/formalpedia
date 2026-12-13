-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativePoissonDiffusionLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:21:19.669148+00:00
-- url     : https://prove2.me/submissions/e3d6d635-cf6c-4ca1-a576-cf750faf0c59

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_63.hex_58.Thm_RefractedLevy2010_Bridges_unitPoissonIncrementLaw
import Theorems.hex_ae.hex_fd.Thm_RefractedLevy2010_Bridges_poissonCountMGF

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (v σ : ℝ) (hv : 0 < v) :
    let X (t : ℝ≥0) (ω : Ω) := (σ*v)*(t:ℝ)-(σ/v)*N ω (v^2*(t:ℝ))
    IsLevyProcess X P ∧ (∀ t, Measurable (X t)) ∧
    ∀ t θ, Integrable (fun ω => Real.exp (θ*X t ω)) P ∧
      (∫ ω,Real.exp (θ*X t ω) ∂P)
      = Real.exp ((t:ℝ)*(v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ))) := by
  intro X
  let A (t : ℝ≥0) := v^2*(t:ℝ)
  have ha (t : ℝ≥0) : 0 ≤ A t := by dsimp [A]; positivity
  have hA : Monotone A := fun _ _ h => mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (sq_nonneg _)
  have hm (t : ℝ≥0) : Measurable (X t) :=
    measurable_const.sub ((hN.meas (A t)).const_mul (σ/v))
  refine ⟨⟨?_,?_,?_,?_⟩,hm,?_⟩
  · funext ω
    simp [X,hN.zero]
  · intro n t ht
    have h := hN.indep_incr n (A ∘ t) (ha _) (hA.comp ht)
    let f (i : Fin n) (z : ℝ) := (σ*v)*((t i.succ:ℝ)-(t i.castSucc:ℝ))-(σ/v)*z
    have hf (i : Fin n) : Measurable (f i) := by dsimp [f]; fun_prop
    have H := h.comp f hf
    have he : (fun i : Fin n => f i ∘ (fun ω => N ω (A (t i.succ))-N ω (A (t i.castSucc)))) =
        fun i => increment X (t i.castSucc) (t i.succ) := by
      funext i ω; dsimp [f,X,A,increment]; ring
    change iIndepFun (fun i : Fin n => f i ∘ (fun ω => N ω (A (t i.succ))-N ω (A (t i.castSucc)))) P at H
    rwa [he] at H
  · intro s t
    let W (a b : ℝ≥0) (ω : Ω) := N ω (A b)-N ω (A a)
    have hmW (a b : ℝ≥0) : Measurable (W a b) := (hN.meas _).sub (hN.meas _)
    have hs := Bridges.unitPoissonIncrementLaw P N hN (A s) (A (s+t)) (ha s)
      (hA (le_add_of_nonneg_right zero_le))
    have ht := Bridges.unitPoissonIncrementLaw P N hN (A 0) (A t) (ha 0) (hA zero_le)
    have htEq : A (s+t)-A s=A t-A 0 := by simp [A,NNReal.coe_add]; ring
    have hID : IdentDistrib (W s (s+t)) (W 0 t) P P :=
      ⟨(hmW _ _).aemeasurable,(hmW _ _).aemeasurable,by simpa only [W,htEq,ht] using hs⟩
    let f (z : ℝ) := (σ*v)*(t:ℝ)-(σ/v)*z
    have hf : Measurable f := by dsimp [f]; fun_prop
    have he₁ : f ∘ W s (s+t)=increment X s (s+t) := by
      funext ω; simp only [Function.comp_apply,f,W,X,A,increment,NNReal.coe_add]; ring
    have he₂ : f ∘ W 0 t=increment X 0 t := by
      funext ω; simp only [Function.comp_apply,f,W,X,A,increment,NNReal.coe_zero]; ring
    simpa only [he₁,he₂] using hID.comp hf
  · refine Eventually.of_forall fun ω t => ?_
    have hC : Continuous A := continuous_const.mul continuous_subtype_val
    have hlin : Continuous (fun t : ℝ≥0 => (σ*v)*(t:ℝ)) := continuous_const.mul continuous_subtype_val
    have hright := (hN.cadlag ω).1 (A t) (ha t)
    refine ⟨hlin.continuousWithinAt.sub (continuousWithinAt_const.mul
      (hright.comp hC.continuousWithinAt (fun u hu => hA hu))),?_⟩
    by_cases ht : 0 < t
    · obtain ⟨l,hl⟩ := (hN.cadlag ω).2 (A t) (mul_pos (sq_pos_of_pos hv) (NNReal.coe_pos.mpr ht))
      have hL : Tendsto A (𝓝[<] t) (𝓝[<] A t) :=
        (hC.continuousWithinAt (s := Iio t)).tendsto_nhdsWithin
          (fun s hs => mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hs) (sq_pos_of_pos hv))
      exact ⟨(σ*v)*(t:ℝ)-(σ/v)*l,hlin.continuousWithinAt.tendsto.sub (tendsto_const_nhds.mul (hl.comp hL))⟩
    · have he : t=0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      exact ⟨0,by simp⟩
  · intro t θ
    let C (ω : Ω) := N ω (A t)
    have hc : Measurable C := hN.meas _
    have hL : P.map C=(poissonMeasure (A t).toNNReal).map (fun n : ℕ => (n:ℝ)) := by
      simpa only [hN.zero,sub_zero,C] using Bridges.unitPoissonIncrementLaw P N hN 0 (A t) le_rfl (ha t)
    let w := -(σ/v)*θ
    let k := θ*((σ*v)*(t:ℝ))
    let g (z : ℝ) := Real.exp (w*z)
    have hg : Measurable g := by dsimp [g]; fun_prop
    obtain ⟨hi,hExp⟩ := Bridges.poissonCountMGF (A t).toNNReal w
    have hi₀ : Integrable g (P.map C) := by
      rw [hL,integrable_map_measure hg.aestronglyMeasurable (measurable_of_countable _).aemeasurable]
      exact hi
    have hi₁ := (integrable_map_measure hg.aestronglyMeasurable hc.aemeasurable).mp hi₀
    have he (ω : Ω) : Real.exp (θ*X t ω)=Real.exp k*g (C ω) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [X,k,w,A,C]; ring
    simp_rw [he]
    refine ⟨hi₁.const_mul _,?_⟩
    rw [integral_const_mul,← integral_map hc.aemeasurable hg.aestronglyMeasurable,hL,
      integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable]
    change Real.exp k*(∫ n : ℕ,Real.exp (w*(n:ℝ)) ∂poissonMeasure (A t).toNNReal)=_
    rw [hExp,← Real.exp_add,Real.coe_toNNReal _ (ha _)]
    congr 1
    dsimp [A,w,k]
    field_simp
    ring
