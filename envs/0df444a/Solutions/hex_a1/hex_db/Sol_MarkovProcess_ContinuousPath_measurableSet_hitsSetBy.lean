-- Prove2me | solution 1 for MarkovProcess.ContinuousPath.measurableSet_hitsSetBy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T12:33:54.494543+00:00
-- url     : https://prove2.me/submissions/53e7199c-65be-4ad4-9d81-6a6524acee8c

import Definitions.hex_5f.hex_a9.Def_MarkovProcess_V3H_Path_Basic_736b8012
import Definitions.hex_06.hex_10.Def_MarkovProcess_V3H_Path_ClosedSetDetection_642089d8
import Definitions.hex_f1.hex_28.Def_MarkovProcess_V3H_Time_CountableDenseTime_721ef7df
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Theorems.hex_2e.hex_9a.Thm_MarkovProcess_ContinuousPath_detectsClosedSetOnIic_iff

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-! # Detecting closed sets from countably many path coordinates -/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set

namespace MarkovProcess

noncomputable section

namespace ContinuousPath

variable {alpha : Type*} [PseudoMetricSpace alpha]

/-- The positive thresholds used to detect zero distance to a closed set. -/
private def detectionThreshold (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)























variable [MeasurableSpace alpha] [BorelSpace alpha]

private theorem measurable_infDist_coordinate (t : NNReal) (F : Set alpha)
    {s : NNReal} (hs : s ≤ t) :
    Measurable[canonicalFiltration (alpha := alpha) t]
      (fun omega : ContinuousPath alpha ↦ Metric.infDist (omega s) F) := by
  have hcoordinate : Measurable[canonicalFiltration (alpha := alpha) t]
      (coordinateProcess (alpha := alpha) s) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le (⟨s, Set.mem_Iic.mpr hs⟩ : Set.Iic t) le_rfl
  have hcoordinate' : Measurable[canonicalFiltration (alpha := alpha) t, borel alpha]
      (coordinateProcess (alpha := alpha) s) :=
    hcoordinate.mono le_rfl (le_of_eq BorelSpace.measurable_eq.symm)
  exact (Metric.continuous_infDist_pt (s := F)).borel_measurable.comp hcoordinate'



end ContinuousPath

end
end MarkovProcess


open MarkovProcess
open MarkovProcess.ContinuousPath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-! # Detecting closed sets from countably many path coordinates -/

open MeasureTheory Set




variable {alpha : Type*} [PseudoMetricSpace alpha]

























variable [MeasurableSpace alpha] [BorelSpace alpha]



namespace MarkovProcess.ContinuousPath

end MarkovProcess.ContinuousPath
open MarkovProcess.ContinuousPath
theorem solution (t : NNReal) (F : Set alpha) (hF : IsClosed F) :
    MeasurableSet[canonicalFiltration (alpha := alpha) t] (hitsSetBy t F) := by
  by_cases hFnonempty : F.Nonempty
  swap
  · have hFempty : F = ∅ := not_nonempty_iff_eq_empty.mp hFnonempty
    have hevent : hitsSetBy t F = ∅ := by
      rw [hFempty]
      ext omega
      simp only [hitsSetBy, Set.mem_ofPred_eq, Set.notMem_empty, exists_const]
    rw [hevent]
    exact @MeasurableSet.empty _ (canonicalFiltration (alpha := alpha) t)
  let A : ℕ → Set (ContinuousPath alpha) := fun n ↦
    {omega | Metric.infDist (omega t) F < detectionThreshold n}
  let B : ℕ → ℕ → Set (ContinuousPath alpha) := fun n k ↦
    if h : DenseTime.castOrderEmbedding (DenseTime.enumeration k) < t then
      {omega | Metric.infDist
        (omega (DenseTime.castOrderEmbedding (DenseTime.enumeration k))) F <
          detectionThreshold n}
    else ∅
  have hA : ∀ n, MeasurableSet[canonicalFiltration (alpha := alpha) t] (A n) := by
    intro n
    exact (measurable_infDist_coordinate t F le_rfl)
      (measurableSet_Iio : MeasurableSet (Set.Iio (detectionThreshold n)))
  have hB : ∀ n k, MeasurableSet[canonicalFiltration (alpha := alpha) t] (B n k) := by
    intro n k
    dsimp only [B]
    split_ifs with hkt
    · exact (measurable_infDist_coordinate t F hkt.le)
        (measurableSet_Iio : MeasurableSet (Set.Iio (detectionThreshold n)))
    · exact @MeasurableSet.empty _ (canonicalFiltration (alpha := alpha) t)
  have hevent : hitsSetBy t F = ⋂ n : ℕ, (A n ∪ ⋃ k : ℕ, B n k) := by
    ext omega
    rw [Set.mem_iInter]
    change (∃ s : Set.Iic t, (restrictIic t omega) s ∈ F) ↔ _
    rw [← detectsClosedSetOnIic_iff t F hF (restrictIic t omega)]
    simp only [DetectsClosedSetOnIic, hFnonempty, true_and, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq, A, B, restrictIic]
    constructor
    · intro hdetect n
      rcases hdetect n with hendpoint | ⟨k, hkt, hk⟩
      · exact Or.inl hendpoint
      · exact Or.inr ⟨k, by rw [dif_pos hkt]; exact hk⟩
    · intro h n
      rcases h n with hendpoint | ⟨k, hk⟩
      · exact Or.inl hendpoint
      · by_cases hkt : DenseTime.castOrderEmbedding (DenseTime.enumeration k) < t
        · exact Or.inr ⟨k, hkt, by simpa only [dif_pos hkt] using! hk⟩
        · simp only [dif_neg hkt, Set.notMem_empty] at hk
  rw [hevent]
  exact MeasurableSet.iInter fun n ↦ (hA n).union (MeasurableSet.iUnion (hB n))
