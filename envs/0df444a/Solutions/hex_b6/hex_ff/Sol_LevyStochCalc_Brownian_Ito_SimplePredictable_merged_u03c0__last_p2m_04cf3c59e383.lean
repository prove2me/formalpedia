-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.merged_u03c0__last_p2m_04cf3c59e383
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:43:28.206006+00:00
-- url     : https://prove2.me/submissions/a65c5599-7170-4544-b304-34b49e8a4a8e

import Definitions.hex_ab.hex_00.Def_LevyStochCalc_Brownian_SimplePredictableRefineCommon_F001
import Mathlib.Tactic


/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Common refinement of two simple predictables and the difference isometry

The common refinement of two `SimplePredictable Ω T` sharing an endpoint: the
merged set of partition points, the merged partition `SimplePredictable.mergedπ`
with its two refining index maps, the induced refinements
`SimplePredictable.commonRefinement_left`/`_right` and their difference
`SimplePredictable.sub_on_common`. These give the difference isometry for simple
integrals (`SimplePredictable.diff_isometry_simple`) and the Cauchy property of
the simple integrals of an `L²`-Cauchy sequence of simple predictables
(`cauchy_of_L2_dense_simple`).
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]



theorem _root_.solution
    {T : ℝ} (H₁ H₂ : SimplePredictable Ω T)
    (h_eq : H₁.partition (Fin.last H₁.N) = H₂.partition (Fin.last H₂.N)) :
    H₁.mergedπ H₂ (Fin.last (H₁.mergedM H₂)) =
      H₁.partition (Fin.last H₁.N)  := by
  refine le_antisymm ?_ ?_
  · exact H₁.mem_mergedPartitionPoints_le_endpoint H₂ h_eq (Finset.orderEmbOfFin_mem _ _ _)
  · have hmem : H₁.partition (Fin.last H₁.N) ∈ H₁.mergedPartitionPoints H₂ :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    have hr := Finset.range_orderEmbOfFin (H₁.mergedPartitionPoints H₂) (H₁.mergedM_card_eq H₂)
    rw [← Finset.mem_coe, ← hr] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [← hk]
    exact ((H₁.mergedPartitionPoints H₂).orderEmbOfFin (H₁.mergedM_card_eq H₂)).monotone (Fin.le_last k)


