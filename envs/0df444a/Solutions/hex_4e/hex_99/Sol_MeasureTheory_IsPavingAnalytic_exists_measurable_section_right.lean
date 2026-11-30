-- Prove2me | solution 1 for MeasureTheory.IsPavingAnalytic.exists_measurable_section_right
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:35:46.845136+00:00
-- url     : https://prove2.me/submissions/ec899e97-8379-43d3-a3cf-b2db1a307dcf

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_8d.hex_e4.Thm_MeasureTheory_IsPavingAnalytic_exists_measurable_section_left
import Theorems.hex_5e.hex_d1.Thm_MeasureTheory_IsPavingAnalytic_image_swap
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s := by
  obtain ⟨τ, A, hτ, hA, hτ_mem, hA_eq⟩ := hs.image_swap.exists_measurable_section_left μ
  rw [Set.image_image] at hA_eq
  exact ⟨τ, A, hτ, hA, fun ω hω ↦ by simpa using hτ_mem ω hω, hA_eq⟩
