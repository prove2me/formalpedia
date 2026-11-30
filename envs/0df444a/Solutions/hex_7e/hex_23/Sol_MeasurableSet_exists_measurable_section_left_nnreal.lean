-- Prove2me | solution 1 for MeasurableSet.exists_measurable_section_left_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:35:46.86306+00:00
-- url     : https://prove2.me/submissions/2ac60987-8ce8-49d4-b2d5-acaa819a9239

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_3a.hex_9e.Thm_MeasurableSet_isMeasurableAnalytic
import Theorems.hex_92.hex_a7.Thm_MeasureTheory_IsMeasurableAnalytic_exists_measurable_section_left_nnreal
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution (hs : MeasurableSet s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.snd '' s ↔ τ ω ≠ ⊤ :=
  hs.isMeasurableAnalytic.exists_measurable_section_left_nnreal μ
