-- Prove2me | solution 1 for MeasurableSet.exists_measurable_section_right_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:42:52.265926+00:00
-- url     : https://prove2.me/submissions/ae2fed2c-6fc7-4eff-a663-af8d10c7be56

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_3a.hex_9e.Thm_MeasurableSet_isMeasurableAnalytic
import Theorems.hex_2c.hex_5a.Thm_MeasureTheory_IsMeasurableAnalytic_exists_measurable_section_right_nnreal
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution
    {s : Set (Ω × ℝ≥0)} (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ :=
  hs.isMeasurableAnalytic.exists_measurable_section_right_nnreal μ
