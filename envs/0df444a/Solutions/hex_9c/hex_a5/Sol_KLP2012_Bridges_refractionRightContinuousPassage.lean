-- Prove2me | solution 1 for KLP2012.Bridges.refractionRightContinuousPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:34:27.971316+00:00
-- url     : https://prove2.me/submissions/8113d23e-8804-4268-82a6-336c0d3f034a

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a4.hex_b6.Thm_Kyprianou_Ch08_StageB_p2m87ex_first_passage_strict_measurable
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology

private theorem upperAsTau {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (upper U a ω : WithTop ℝ≥0) = tauPlus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

private theorem upperStop {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (hRight : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a : ℝ) :
    IsStoppingTime 𝓕 (fun ω => (upper U a ω : WithTop ℝ≥0)) := by
  let S : Type := Set.range (fun ω : Ω => fun t : ℝ≥0 => U t ω)
  let J : Ω → S := fun ω => ⟨fun t => U t ω,⟨ω,rfl⟩⟩
  let Z : ℝ≥0 → S → ℝ := fun t ω => ω.1 t
  have hZ (t : ℝ≥0) : Measurable (Z t) := (measurable_pi_apply t).comp measurable_subtype_coe
  have hz : HasMeasurableRightContinuousPaths Z := by
    refine ⟨hZ,?_⟩
    rintro t ⟨_,⟨ω,rfl⟩⟩ ε hε
    obtain ⟨d,hd,h⟩ := Metric.continuousWithinAt_iff.mp (hRight ω t) ε hε
    refine ⟨d,hd,fun s hs hs' => ?_⟩
    have hds : dist s t < d := by
      change dist (s : ℝ) (t : ℝ) < d
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
      linarith
    exact Real.dist_eq (U s ω) (U t ω) ▸ h (mem_Ici.mpr (by exact_mod_cast hs.le)) hds
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have hc : MeasurableSpace.comap J (PerfCorrMSQ.natFiltr Z t) ≤ 𝓕 t := by
    unfold PerfCorrMSQ.natFiltr
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact iSup_le fun s => iSup_le fun hs =>
      ((hU s).mono (𝓕.mono hs) le_rfl).comap_le
  have hh := (comap_measurable J) (Kyprianou.Ch08.StageB.p2m87ex_first_passage_strict_measurable Z a t hz)
  apply hc _ ?_
  have hs : {ω : Ω | (upper U a ω : WithTop ℝ≥0) < t} =
      J ⁻¹' {w : S | tauPlus Z a w < (t : WithTop ℝ≥0)} := by
    ext ω
    change (upper U a ω : WithTop ℝ≥0) < t ↔ tauPlus U a ω < t
    rw [upperAsTau]
    exact Iff.rfl
  exact hs.symm ▸ hh

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) (a : ℝ) :
    IsStoppingTime 𝓕 (fun ω => (upper U a ω : WithTop ℝ≥0)) ∧
    IsStoppingTime 𝓕 (fun ω => (lower U a ω : WithTop ℝ≥0)) := by
  refine ⟨upperStop 𝓕 U hU hR a,?_⟩
  have hN : Adapted 𝓕 (fun t ω => -U t ω) := fun t => (hU t).neg
  have h := upperStop 𝓕 (fun t ω => -U t ω) hN (fun ω t => (hR ω t).neg) (-a)
  simpa only [upper, lower, neg_lt_neg_iff] using h
