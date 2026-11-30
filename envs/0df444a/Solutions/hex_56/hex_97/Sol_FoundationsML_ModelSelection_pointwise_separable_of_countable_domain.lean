-- Prove2me | solution 1 for FoundationsML.ModelSelection.pointwise_separable_of_countable_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:00.334598+00:00
-- url     : https://prove2.me/submissions/1f2af5cc-1fdf-4f4f-9289-1cc2dba00cd3

import Mathlib

theorem solution {X : Type*} [Countable X] (H : Set (X → ℝ)) :
    ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ H ∧
      ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense H
  refine ⟨Subtype.val '' s, hsc.image _, by rintro _ ⟨y, _, rfl⟩; exact y.2, ?_⟩
  intro h hh
  have hmem : (⟨h, hh⟩ : H) ∈ closure s := hsd ⟨h, hh⟩
  have hcl : h ∈ closure (Subtype.val '' s) :=
    map_mem_closure continuous_subtype_val hmem (fun a ha => Set.mem_image_of_mem _ ha)
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  exact ⟨q, hq, fun x => (tendsto_pi_nhds.1 hlim) x⟩
