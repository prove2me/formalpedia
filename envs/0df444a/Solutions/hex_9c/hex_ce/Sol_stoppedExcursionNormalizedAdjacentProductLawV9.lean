-- Prove2me | solution 1 for stoppedExcursionNormalizedAdjacentProductLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:27:24.432405+00:00
-- url     : https://prove2.me/submissions/2c6cc071-0d8c-460f-98d9-b69ee640be82

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_1a.hex_22.Thm_stoppedExcursionAdjacentWindowFactorisationV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config) (s u : NNReal) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    Measure.map (fun w => (pre s w,next w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u)) := by
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
  let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  have hr (R : Set E) (hR : MeasurableSet R) :
      Measurable (fun μ : Measure E => μ.restrict R) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [Measure.restrict_apply hA,Function.comp_def] using Measure.measurable_coe (hA.inter hR)
  have hp (t : NNReal) : Measurable (pre t) :=
    (hr _ (measurableSet_le measurable_fst measurable_const)).comp hConfig
  have hm : Measurable (fun a : E => (a.1-s,a.2)) :=
    (measurable_fst.sub_const _).prodMk measurable_snd
  have hmap : Measurable (fun μ : Measure E => μ.map (fun a : E => (a.1-s,a.2))) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [Measure.map_apply hm hA,Function.comp_def] using Measure.measurable_coe (hm hA)
  have hn : Measurable next :=
    (hr _ (measurableSet_le measurable_fst measurable_const)).comp
      (hmap.comp ((hr _ (measurableSet_lt measurable_const measurable_fst)).comp hConfig))
  have hnt (t : NNReal) : P (alive t) ≠ ⊤ := measure_ne_top _ _
  have hnz (t : NNReal) : P (alive t) ≠ 0 :=
    ((hSurv t).trans_ne ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'))
  have hab (t : NNReal) : P (alive t) = ENNReal.ofReal (Real.exp (-q*(t:ℝ))) := hSurv t
  have hProd : P (alive (s+u)) = P (alive s) * P (alive u) := by
    rw [hab (s+u),hab s,hab u,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
      NNReal.coe_add,mul_add]
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel (hnz t) (hnt t)]
  letI : IsProbabilityMeasure (Q (s+u)) := hQ (s+u)
  letI : IsProbabilityMeasure (Q u) := hQ u
  change Measure.map (fun w => (pre s w,next w)) (Q (s+u)) =
    (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u))
  have hpair := (hp s).prodMk hn
  letI : IsProbabilityMeasure (Measure.map (pre u) (Q u)) :=
    Measure.isProbabilityMeasure_map (hp u).aemeasurable
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hpair (hA.prod hB),Measure.prod_prod,Measure.map_apply (hp s) hA,
    Measure.map_apply (hp u) hB]
  have hEval (t : NNReal) (D : Set Ω) (hD : MeasurableSet D) :
      Q t D = (P (alive t))⁻¹ * P (D ∩ alive t) := by
    rw [show Q t = (P (alive t))⁻¹ • P.restrict (alive t) from rfl,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply hD]
  rw [hEval _ _ (hpair (hA.prod hB)),hEval _ _ (hp s hA),hEval _ _ (hp u hB)]
  have he : P ((fun w => (pre s w,next w)) ⁻¹' (A ×ˢ B) ∩ alive (s+u)) =
      P (pre s ⁻¹' A ∩ alive s) * P (pre u ⁻¹' B ∩ alive u) := by
    have h := stoppedExcursionAdjacentWindowFactorisationV8 P life term config hReg s u A B hA hB
    have hL : (fun w => (pre s w,next w)) ⁻¹' (A ×ˢ B) ∩ alive (s+u) =
        {w | ((s+u : NNReal) : WithTop NNReal) < life w ∧ pre s w ∈ A ∧ next w ∈ B} := by
      ext w; exact and_comm
    rw [hL]
    simpa only [Set.preimage,Set.setOf_and,Set.inter_comm] using h
  rw [he,hProd,ENNReal.mul_inv (Or.inr (hnt u)) (Or.inl (hnt s))]
  ac_rfl
