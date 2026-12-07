-- Prove2me | solution 1 for MeasureTheory.IsPavingAnalytic.exists_measurable_section_left_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:19:33.110271+00:00
-- url     : https://prove2.me/submissions/76278a7e-6e46-4d0d-ae35-71b45b7ccb21

import Definitions.hex_59.hex_1b.Def_BrownianMotion_Choquet_MeasurableSection_F001
import Theorems.hex_15.hex_c0.Thm_MeasureTheory_setOf_debut_ne_top_eq_of_isBot
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
open private sectionSeq sectionSeq_eq_of_ne_top_of_ge antitone_sectionSeq sectionSeq_mem debut_ne_top_iff_ae from Definitions.hex_59.hex_1b.Def_BrownianMotion_Choquet_MeasurableSection_F001
theorem solution
    (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.snd '' s ↔ τ ω ≠ ⊤ := by
  rw [← ae_toFinite]
  refine ⟨fun ω ↦ ⨅ n, (sectionSeq μ.toFinite hs n).1 ω, ?_, ?_, ?_⟩
  · exact Measurable.iInf fun n ↦ (sectionSeq μ.toFinite hs n).2
  · intro ω hω
    rw [← lt_top_iff_ne_top] at hω
    simp only [iInf_lt_top] at hω ⊢
    obtain ⟨n, hn⟩ := hω
    have : ⨅ n, (sectionSeq μ.toFinite hs n).1 ω = (sectionSeq μ.toFinite hs n).1 ω := by
      have h_eq m (hm : n ≤ m) := sectionSeq_eq_of_ne_top_of_ge hs hn.ne hm
      refine tendsto_nhds_unique (f := fun n ↦ (sectionSeq μ.toFinite hs n).1 ω) (l := atTop) ?_ ?_
      · exact tendsto_atTop_iInf fun n m hnm ↦ antitone_sectionSeq hs hnm ω
      · refine tendsto_nhds_of_eventually_eq ?_
        simp only [eventually_atTop]
        exact ⟨n, h_eq⟩
    rw [this]
    exact sectionSeq_mem hs hn.ne
  · simpa only [← setOf_debut_ne_top_eq_of_isBot (show IsBot (0 : ℝ≥0) from isBot_bot), Set.mem_ofPred_eq] using (debut_ne_top_iff_ae (μ := μ.toFinite) hs)
