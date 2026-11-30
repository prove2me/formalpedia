-- Prove2me | solution 1 for MeasureTheory.IsPavingAnalytic.exists_measurable_section_right_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:28:00.724481+00:00
-- url     : https://prove2.me/submissions/bf86d349-5627-4c38-9217-fbc017af6e4a

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_9b.hex_55.Thm_MeasureTheory_IsPavingAnalytic_exists_measurable_section_left_nnreal
import Theorems.hex_5e.hex_d1.Thm_MeasureTheory_IsPavingAnalytic_image_swap
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution
    {s : Set (Ω × ℝ≥0)} (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ := by
  obtain ⟨τ, hτ_meas, hτ_mem, hτ_eq⟩ :=
    hs.image_swap.exists_measurable_section_left_nnreal μ
  rw [Set.image_image] at hτ_eq
  exact ⟨τ, hτ_meas, fun ω hω ↦ by grind, hτ_eq⟩
