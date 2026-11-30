-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.sw1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:30:55.219917+00:00
-- url     : https://prove2.me/submissions/955f2c8f-d1b7-400a-9fe1-2a6e240901c9

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
import Theorems.hex_61.hex_c9.Thm_PositivityTheory_KB_BlockInvariants_WeightOneEmbedding_bic
import Theorems.hex_f5.hex_68.Thm_P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e
import Theorems.hex_ba.hex_3c.Thm_P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a
import Theorems.hex_f8.hex_a3.Thm_P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open WeightOneEmbedding
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : PlacePermOperatorBicommutantSpan := by
  intro W _ _ m q T hT
  set S := Set.range fun p : Equiv.Perm (Fin q) × (Fin q → W) => (perm' (m := m) p.1 p.2)
  have hgen : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ Submodule.span ℂ S := by
    rintro _ ⟨⟨σ, w⟩, rfl⟩ _ ⟨⟨τ, v⟩, rfl⟩
    dsimp only
    rw [perm'_mul]
    split_ifs
    · exact Submodule.subset_span ⟨(σ * τ, w), rfl⟩
    · exact Submodule.zero_mem _
  refine bic (Submodule.span ℂ S) ?_ ?_ ?_ T ?_
  · rw [one_eq_sum_perm']
    exact Submodule.sum_mem _ fun w _ => Submodule.subset_span ⟨(1, w), rfl⟩
  · intro a ha b hb
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hgen x hx y hy
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨σ, w⟩, rfl⟩ := hx
      dsimp only
      rw [perm'_star]
      exact Submodule.subset_span ⟨(σ⁻¹, w ∘ σ), rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx
  · intro Z hZ
    exact hT Z fun σ w => hZ _ (Submodule.subset_span ⟨(σ, w), rfl⟩)
end PositivityTheory.KB.BlockInvariants
