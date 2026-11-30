-- Prove2me | solution 1 for MeasureTheory.IsPavingAnalytic.exists_measurable_section_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:28:00.736442+00:00
-- url     : https://prove2.me/submissions/53d795f7-88f1-4af5-9773-013b4289a11f

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_9b.hex_55.Thm_MeasureTheory_IsPavingAnalytic_exists_measurable_section_left_nnreal
import Theorems.hex_62.hex_cf.Thm_MeasureTheory_IsPavingAnalytic_image_measurableEmbedding
import Theorems.hex_94.hex_06.Thm_MeasureTheory_exists_measurableEmbedding_nnreal
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_nnreal 𝓨
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_id fun _ ↦ inferInstance
  obtain ⟨τ, hτ, hτ_mem, hτ_ae⟩ :=
    (hs.image_measurableEmbedding (he.prodMap .id)).exists_measurable_section_left_nnreal μ
  refine ⟨fun ω ↦ g (τ ω).untopA, {ω | τ ω ≠ ⊤}, hg.comp hτ.untopA,
    ((measurableSet_singleton ⊤).preimage hτ).compl, fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨⟨y, ω'⟩, hy, h_eq⟩ := hτ_mem ω hω
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h_eq
    obtain ⟨h_eq, rfl⟩ := h_eq
    beta_reduce
    rwa [← h_eq, show g (e y) = y from congrFun hge y]
  · have h_snd : Prod.snd '' (Prod.map e id '' s) = Prod.snd '' s := by rw [Set.image_image]; rfl
    rw [h_snd] at hτ_ae
    filter_upwards [hτ_ae] with ω hω using propext hω.symm
