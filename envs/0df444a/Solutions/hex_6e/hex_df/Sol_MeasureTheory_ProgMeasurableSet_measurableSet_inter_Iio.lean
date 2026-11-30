-- Prove2me | solution 1 for MeasureTheory.ProgMeasurableSet.measurableSet_inter_Iio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:26:12.069143+00:00
-- url     : https://prove2.me/submissions/8f266bbe-b472-4b98-93b6-a65ac7df6b25

import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Theorems.hex_be.hex_f1.Thm_MeasureTheory_Capacity_mono
import Theorems.hex_8d.hex_e0.Thm_MeasureTheory_MeasurableSpace_prod_mono
import Theorems.hex_c3.hex_67.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_inter_Iic


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [FirstCountableTopology ι] [OrderTopology ι]
    {mι : MeasurableSpace ι} [OpensMeasurableSpace ι]
    {E : Set (ι × Ω)} {𝓕 : Filtration ι mΩ} (hE : ProgMeasurableSet E 𝓕) (t : ι) :
    MeasurableSet[mι.prod (𝓕 t)] (E ∩ (Set.Iio t ×ˢ .univ)) := by
  by_cases ht : 𝓝[<] t = ⊥
  · rw [nhdsLT_eq_bot_iff] at ht
    cases ht with
    | inl ht =>
      have h_empty : Set.Iio t = ∅ := by ext x; simp [ht x]
      simp [h_empty]
    | inr ht =>
      obtain ⟨s, hst, hs⟩ := ht
      simp only [not_lt] at hs
      have h_eq_Iic : Set.Iio t = Set.Iic s := by
        ext x
        simp only [Set.mem_Iio, Set.mem_Iic]
        rcases le_or_gt x s <;> grind
      rw [h_eq_Iic]
      have hs := hE.measurableSet_inter_Iic s
      have h_le : mι.prod (𝓕 s) ≤ mι.prod (𝓕 t) := MeasurableSpace.prod_mono le_rfl (𝓕.mono hst.le)
      exact h_le _ hs
                                                                     
  obtain ⟨s, hs_gt, hs_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (mem_closure_iff_nhdsWithin_neBot.mpr ⟨ht⟩)
  have h_iUnion : ⋃ i, Set.Iic (s i) = Set.Iio t :=
    iUnion_Iic_eq_Iio_of_lt_of_tendsto hs_gt hs_tendsto
  rw [← h_iUnion, Set.iUnion_prod_const, Set.inter_iUnion]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hs := hE.measurableSet_inter_Iic (s i)
  have h_le : mι.prod (𝓕 (s i)) ≤ mι.prod (𝓕 t) := MeasurableSpace.prod_mono le_rfl
    (𝓕.mono (hs_gt _).le)
  exact h_le _ hs
