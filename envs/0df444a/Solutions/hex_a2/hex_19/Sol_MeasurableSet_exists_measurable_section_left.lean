-- Prove2me | solution 1 for MeasurableSet.exists_measurable_section_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:42:52.264985+00:00
-- url     : https://prove2.me/submissions/80a229d9-04ed-401e-b3c3-85c6a2ae26d0

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_3a.hex_9e.Thm_MeasurableSet_isMeasurableAnalytic
import Theorems.hex_f0.hex_ce.Thm_MeasureTheory_IsMeasurableAnalytic_exists_measurable_section_left
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_left μ
