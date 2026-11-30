-- Prove2me | solution 1 for MeasureTheory.exists_measurableEmbedding_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:43.127965+00:00
-- url     : https://prove2.me/submissions/0ef5d3bd-236d-4fb6-95f3-71990f157472

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003


/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

open MeasureTheory
theorem solution (𝓨 : Type*) [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] :
    ∃ e : 𝓨 → ℝ≥0, MeasurableEmbedding e := by
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hg : MeasurableEmbedding g := (Real.continuous_exp.subtype_mk _).measurableEmbedding
    fun x y h ↦ Real.exp_injective (congrArg Subtype.val h)
  exact ⟨g ∘ embeddingReal 𝓨, hg.comp (measurableEmbedding_embeddingReal 𝓨)⟩
