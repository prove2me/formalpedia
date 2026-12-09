-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.adaptedOccupationDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:06.581865+00:00
-- url     : https://prove2.me/submissions/a0a8ee31-de10-43ab-b40b-eb507b76ba63

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (s : ℝ≥0) (p q : ℝ) :
    Measurable[𝓕 s] (fun ω => Real.exp (-q*(s:ℝ)-p*
      (negativeOccupation (riskProcess L x D) s ω).toReal)) := by
  let X₀ (t : ℝ≥0) (ω : Ω) := L.X (min t s) ω
  let D₀ (t : ℝ≥0) (ω : Ω) := D (s-t) ω
  have hXm (t : ℝ≥0) : Measurable[𝓕 s] (X₀ t) :=
    (L.adapted (min t s)).mono (𝓕.mono (min_le_right t s)) le_rfl
  have hDm (t : ℝ≥0) : Measurable[𝓕 s] (D₀ t) :=
    (hD.2.2.2 (s-t)).mono (𝓕.mono tsub_le_self) le_rfl
  have hXr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u => X₀ u ω) (Ici t) t := by
    have hc : Continuous (fun u : ℝ≥0 => min u s) := continuous_id.min continuous_const
    have hm : MapsTo (fun u : ℝ≥0 => min u s) (Ici t) (Ici (min t s)) :=
      fun u hu => min_le_min_right _ (mem_Ici.mp hu)
    exact (L.rightCont ω (min t s)).comp (f := fun u : ℝ≥0 => min u s) (x := t) hc.continuousWithinAt hm
  have hDr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u => D₀ u ω) (Ici t) t := by
    have hc : Continuous (fun u : ℝ≥0 => s-u) := by
      simp only [NNReal.sub_def]
      exact continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
    have hm : MapsTo (fun u : ℝ≥0 => s-u) (Ici t) (Iic (s-t)) :=
      fun u hu => tsub_le_tsub_left (mem_Ici.mp hu) _
    exact (hD.2.2.1 ω (s-t)).comp hc.continuousWithinAt hm
  have hxj := @rightContinuous_measurable_sections_joint_evaluation Ω (𝓕 s) X₀ hXm hXr
  have hdj := @rightContinuous_measurable_sections_joint_evaluation Ω (𝓕 s) D₀ hDm hDr
  let V (t : ℝ) (ω : Ω) := x+X₀ t.toNNReal ω-D₀ (s-t.toNNReal) ω
  let B : Set (Ω × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (s:ℝ) ∧ V z.2 z.1 < 0}
  have hv : @Measurable (Ω × ℝ) ℝ ((𝓕 s).prod inferInstance) _ (fun z => V z.2 z.1) :=
    (measurable_const.add (hxj.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))).sub
      (hdj.comp ((measurable_const.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_fst))
  have hb : @MeasurableSet (Ω × ℝ) ((𝓕 s).prod inferInstance) B :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt hv measurable_const))
  have hm : Measurable[𝓕 s] (fun ω : Ω => volume (Prod.mk ω ⁻¹' B)) :=
    @measurable_measure_prodMk_left Ω ℝ (𝓕 s) _ volume _ B hb
  have hB (ω : Ω) : volume (Prod.mk ω ⁻¹' B) =
      negativeOccupation (riskProcess L x D) s ω := by
    unfold negativeOccupation
    congr 1
    ext t
    change (0<t ∧ t≤(s:ℝ) ∧ V t ω<0) ↔ _
    by_cases ht : 0 < t ∧ t ≤ (s:ℝ)
    · have hts : t.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr ht.2
      have ht' : s-(s-t.toNNReal) = t.toNNReal := tsub_tsub_cancel_of_le hts
      simp only [ht.1,ht.2,true_and,V,X₀,D₀,min_eq_left hts,ht',riskProcess,mem_setOf_eq]
    · constructor <;> intro H <;> exact False.elim (ht ⟨H.1,H.2.1⟩)
  simp_rw [hB] at hm
  exact ((measurable_const.sub (measurable_const.mul hm.ennreal_toReal))).exp
