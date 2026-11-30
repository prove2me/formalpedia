-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.closedEntranceZeroOneComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:35:19.625954+00:00
-- url     : https://prove2.me/submissions/12c4b7e3-316f-4e80-bda7-c3349d3c54ca

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
import Theorems.hex_17.hex_9e.Thm_Kyprianou_Ch05_levyCountableHitRegularZeroOneV1
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Closed positive-half-line regularity is a zero-one event on a complete
probability space, using the open-half-line and singleton-hit laws. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  obtain ⟨F,hF,_,_⟩ :=
    Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  let A : Set Omega := {w | firstEntranceTime X 0 (Ioi 0) w = 0}
  let B : Set Omega := {w | firstEntranceTime X 0 {0} w = 0}
  let C : Set Omega := {w | firstEntranceTime X 0 (Ici 0) w = 0}
  have hA : P A = 0 ∨ P A = 1 :=
    Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne P X hX
  have hB : P B = 0 ∨ P B = 1 := by
    have hz := Kyprianou.Ch05.levyCountableHitRegularZeroOneV1 P F Y hY hF
      (fun _ : Nat => (0 : Real))
    dsimp only at hz
    simp only [iInf_const] at hz
    have he : B = {w | Kyprianou.Ch03.firstHittingTime Y {0} w = 0} := by
      ext w
      have hs : {t : NNReal | 0 < t ∧ X t w ∈ ({0} : Set Real)} =
          {t : NNReal | 0 < t ∧ Y t w ∈ ({0} : Set Real)} := by
        ext t
        by_cases ht : t = 0
        · simp [ht]
        · simp [Y,ht]
      change firstEntranceTime X 0 {0} w = 0 ↔
        Kyprianou.Ch03.firstHittingTime Y {0} w = 0
      unfold firstEntranceTime Kyprianou.Ch03.firstHittingTime
      simp only [zero_add]
      rw [hs]
    rw [he]
    exact hz
  have hC : C = A ∪ B := by
    ext w
    have hs : {t : NNReal | 0 < t ∧ X t w ∈ Ici (0 : Real)} =
        {t : NNReal | 0 < t ∧ X t w ∈ Ioi (0 : Real)} ∪
        {t : NNReal | 0 < t ∧ X t w ∈ ({0} : Set Real)} := by
      ext t
      simp only [mem_setOf_eq,mem_Ici,mem_union,mem_Ioi,mem_singleton_iff]
      constructor
      · rintro ⟨ht,hx⟩
        rcases lt_or_eq_of_le hx with h | h
        · exact Or.inl ⟨ht,h⟩
        · exact Or.inr ⟨ht,h.symm⟩
      · rintro (⟨ht,hx⟩ | ⟨ht,hx⟩)
        · exact ⟨ht,hx.le⟩
        · exact ⟨ht,hx.ge⟩
    change firstEntranceTime X 0 (Ici 0) w = 0 ↔
      firstEntranceTime X 0 (Ioi 0) w = 0 ∨ firstEntranceTime X 0 {0} w = 0
    unfold firstEntranceTime
    simp only [zero_add]
    rw [hs,image_union,sInf_union]
    have hbot (a b : WithTop NNReal) : a ⊓ b = 0 ↔ a = 0 ∨ b = 0 := by
      rcases le_total a b with h | h
      · rw [inf_eq_left.mpr h]
        exact ⟨Or.inl,fun hz => hz.elim id (fun he => le_antisymm (h.trans_eq he) bot_le)⟩
      · rw [inf_eq_right.mpr h]
        exact ⟨Or.inr,fun hz => hz.elim (fun he => le_antisymm (h.trans_eq he) bot_le) id⟩
    exact hbot _ _
  change P C = 1 ∨ P C = 0
  rw [hC]
  rcases hA with ha | ha
  · rcases hB with hb | hb
    · right
      exact le_antisymm (by simpa [ha,hb] using measure_union_le A B) bot_le
    · left
      apply le_antisymm (by simpa using measure_mono (μ := P) (subset_univ (A ∪ B)))
      rw [← hb]
      exact measure_mono subset_union_right
  · left
    apply le_antisymm (by simpa using measure_mono (μ := P) (subset_univ (A ∪ B)))
    rw [← ha]
    exact measure_mono subset_union_left
