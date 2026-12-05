-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceReflectedOriginCdfSqueezeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:23.184557+00:00
-- url     : https://prove2.me/submissions/8234e8b4-dcf4-4c8c-ad0c-aa87dbfe6a55

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_52.hex_25.Thm_Kyprianou_Ch08_StageB_fixedTimeLevyInfimumReflectionReversalV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem originCdfBddBelow (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨l,hl⟩ := (hf t).2
    exact ⟨(hf t).1.neg,⟨-l,hl.neg⟩⟩
  obtain ⟨b,hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-b,?_⟩
  rintro z ⟨s,hs,rfl⟩
  have hh : -f s ≤ b := hb ⟨s,hs,rfl⟩
  linarith only [hh]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (y : ℝ) (hy : 0 ≤ y) (t : ℝ≥0) :
    P {ω | (t : WithTop ℝ≥0) < tauPlus X y ω} ≤ P {ω | reflectAtInf X 0 t ω ≤ y} ∧
    P {ω | reflectAtInf X 0 t ω ≤ y} ≤ P {ω | (t : WithTop ℝ≥0) ≤ tauPlus X y ω} := by
  obtain ⟨Y,hY,hYm,hYc,hEq⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P X hX
  have hRev : P {ω | reflectAtInf X 0 t ω ≤ y} =
      P {ω | ∀ s : ℝ≥0, s ≤ t → X s ω ≤ y} := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht | ht
    · subst t
      congr 1
      ext ω
      have h0 : X 0 ω = 0 := congrFun hX.start_zero ω
      have hA : {z : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ z = X s ω} = {0} := by
        ext z
        simp only [le_zero_iff,exists_eq_left,h0,mem_ofPred_eq,mem_singleton_iff]
      have hR : reflectAtInf X 0 0 ω = 0 := by
        change X 0 ω - min (sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ z = X s ω}) (-0) = 0
        rw [hA,csInf_singleton,h0,neg_zero,min_self,sub_zero]
      change reflectAtInf X 0 0 ω ≤ y ↔ ∀ s : ℝ≥0, s ≤ 0 → X s ω ≤ y
      rw [hR]
      exact ⟨fun h s hs => (show s = 0 from le_antisymm hs zero_le).symm ▸ (h0.symm ▸ h), fun _ => hy⟩
    · calc
        _ = P {ω | ∀ s : ℝ≥0, s ≤ t → Y t ω - Y s ω ≤ y} := by
          apply measure_congr
          filter_upwards [hEq] with ω hω
          let A : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ t ∧ z = Y s ω}
          have hB := originCdfBddBelow (fun s => Y s ω) (hYc ω) t
          have hm : sInf A ≤ 0 := csInf_le hB ⟨0,zero_le,(congrFun hY.start_zero ω).symm⟩
          have hReflect : reflectAtInf X 0 t ω = Y t ω - sInf A := by
            simp only [reflectAtInf,runningInf,← hω,neg_zero]
            change Y t ω - min (sInf A) 0 = _
            rw [min_eq_left hm]
          apply propext
          change reflectAtInf X 0 t ω ≤ y ↔ ∀ s : ℝ≥0, s ≤ t → Y t ω - Y s ω ≤ y
          rw [hReflect]
          constructor
          · intro h s hs
            have hms : sInf A ≤ Y s ω := csInf_le hB ⟨s,hs,rfl⟩
            linarith only [h,hms]
          · intro h
            have hi : Y t ω-y ≤ sInf A := by
              refine le_csInf ⟨Y t ω,t,le_rfl,rfl⟩ ?_
              rintro z ⟨s,hs,rfl⟩
              linarith only [h s hs]
            linarith only [hi]
        _ = P {ω | ∀ s : ℝ≥0, s ≤ t → Y s ω ≤ y} :=
          fixedTimeLevyInfimumReflectionReversalV1 P Y hY hYm
            (fun ω s => (hYc ω s).1) t ht y
        _ = _ := by
          apply measure_congr
          filter_upwards [hEq] with ω hω
          change (∀ s : ℝ≥0, s ≤ t → Y s ω ≤ y) =
            (∀ s : ℝ≥0, s ≤ t → X s ω ≤ y)
          simp only [hω]
  rw [hRev]
  constructor <;> apply measure_mono
  · intro ω hω s hs
    rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | h0
    · rw [congrFun hX.start_zero ω]
      exact hy
    · by_contra! hbad
      have hτ : tauPlus X y ω ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s,h0,rfl,hbad⟩
      exact (not_lt_of_ge (hτ.trans (WithTop.coe_le_coe.mpr hs))) hω
  · intro ω hω
    change (t : WithTop ℝ≥0) ≤ tauPlus X y ω
    unfold tauPlus
    apply le_sInf
    rintro _ ⟨s, _, rfl, hs⟩
    exact le_of_not_gt (fun h => (not_lt_of_ge (hω s (WithTop.coe_lt_coe.mp h).le)) hs)
