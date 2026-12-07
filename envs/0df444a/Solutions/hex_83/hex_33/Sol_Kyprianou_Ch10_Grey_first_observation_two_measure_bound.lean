-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.first_observation_two_measure_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:49:57.119344+00:00
-- url     : https://prove2.me/submissions/c3d3e275-f5db-4548-9153-ba078b15c48f

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[past i] (A i))
    (K : ℝ≥0∞)
    (h : ∀ i (B : Set Ω), MeasurableSet[past i] B → B ⊆ A i → Q B ≤ K * P B) :
    Q (⋃ i, A i) ≤ K * P (⋃ i, A i) := by
  classical
  let E (F : Finset ι) := ⋃ i ∈ F, A i
  have hfinite (F : Finset ι) : Q (E F) ≤ K * P (E F) := by
    induction F using Finset.induction_on_max with
    | empty => simp [E]
    | insert j F hj ih =>
      let B := A j \ E F
      have hOld : MeasurableSet[past j] (E F) :=
        MeasurableSet.biUnion F.countable_toSet (fun i hi => hp (hj i hi).le _ (hA i))
      have hB := @MeasurableSet.diff Ω (past j) _ _ (hA j) hOld
      have hBm := hm j B hB
      have hjB := h j B hB sdiff_subset
      have hUnion : E (insert j F) = E F ∪ B := by
        have hfun : E (insert j F) = A j ∪ E F := by
          ext w
          simp only [E,Finset.mem_insert,mem_iUnion,mem_union]
          aesop
        rw [hfun]
        ext w
        simp only [B,mem_union,Set.mem_sdiff]
        tauto
      have hDisj : Disjoint (E F) B := disjoint_sdiff_right
      rw [hUnion,measure_union hDisj hBm,measure_union hDisj hBm,mul_add]
      exact add_le_add ih hjB
  have hcover : (⋃ i, A i) = ⋃ F : Finset ι, E F := by
    ext w
    simp only [E,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨{i},i,by simp,hi⟩
    · rintro ⟨F,i,_,hi⟩
      exact ⟨i,hi⟩
  have he : Monotone E := by
    intro F G hFG w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨hF,hAi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hFG hF,hAi⟩⟩
  conv_lhs => rw [hcover, he.measure_iUnion]
  exact iSup_le fun F => (hfinite F).trans (mul_le_mul' le_rfl (measure_mono (by rw [hcover]; exact subset_iUnion E F)))
