-- Prove2me | solution 1 for Mata2024.Bridges.switchAdaptedUpperBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:43.83852+00:00
-- url     : https://prove2.me/submissions/f106fbd4-dd8b-4536-bfd8-491ea4a6efdb

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) :
    ∃ B : ℝ≥0 → Ω → ℝ, Adapted (S.Fmap i) B ∧
      (∀ ω t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      (∀ ω t, B t ω ∈ range b) ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t, B t ω = b (S.H t ω)) := by
  classical
  have H := hS
  obtain ⟨_,hb,_,_,_,_,hSteps,_,_,_,_,_,hF⟩ := H
  have hc : ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s => b (S.H s ω)) (Ici t) t := by
    filter_upwards [hSteps i,Mata2024.Bridges.switchEpochBracket S hS i] with ω ho hE
    intro t
    let n := segmentIndex S t ω
    have H := (hE.2.2.2.2 t n).mp rfl
    have hc : ContinuousWithinAt (fun _ : ℝ≥0 => b (S.state n ω)) (Ici t) t :=
      continuousWithinAt_const
    apply hc.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.2)] with s hs hbound
    have hs' : segmentIndex S s ω = n :=
      (hE.2.2.2.2 s n).mpr ⟨H.1.trans hs,hbound⟩
    rw [(ho.2.2.2 s).1,hs']
  obtain ⟨Q,hQsub,hQm,hQzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let B (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ Q then b i else b (S.H t ω)
  have hnF (t : ℝ≥0) : MeasurableSet[S.Fmap i t] Q := by
    rw [(hF i).2.2.2 t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨Q,hQm,hQzero,Subset.rfl⟩)
  have hm : Measurable b := fun _ _ => hb _
  refine ⟨B,fun t => Measurable.ite (hnF t) measurable_const (hm.comp ((hF i).2.1 t)),?_,?_,?_⟩
  · intro ω t
    by_cases hw : ω ∈ Q
    · simpa only [B,if_pos hw] using (continuousWithinAt_const (b := b i))
    · have hC : ∀ t : ℝ≥0, ContinuousWithinAt (fun s => b (S.H s ω)) (Ici t) t :=
        Classical.byContradiction (fun h => hw (hQsub h))
      simpa only [B,if_neg hw] using hC t
  · intro ω t
    by_cases h : ω ∈ Q <;> simp [B,h]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hQzero] with ω hω
    exact fun _ => if_neg hω
