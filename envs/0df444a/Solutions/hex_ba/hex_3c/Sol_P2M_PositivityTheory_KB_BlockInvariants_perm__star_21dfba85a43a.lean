-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:32.143992+00:00
-- url     : https://prove2.me/submissions/1fe6d8a4-1bbe-4550-bd70-7ecb4b3280b3

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan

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
theorem _root_.solution (σ : Equiv.Perm (Fin q)) (w : Fin q → W) :
    (perm' (m := m) σ w)ᴴ = perm' σ⁻¹ (w ∘ σ) := by
  ext I J
  simp only [perm', conjTranspose_apply, of_apply]
  have e : (∀ i, (J i).1 = w i) ∧ I = J ∘ σ ↔ (∀ i, (I i).1 = (w ∘ σ) i) ∧ J = I ∘ ⇑(σ⁻¹) := by
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨fun i => h1 (σ i), ?_⟩
      funext i; simp
    · rintro ⟨h1, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · have := h1 (σ⁻¹ i); simpa using this
      · funext i; simp
  by_cases h : (∀ i, (J i).1 = w i) ∧ I = J ∘ σ
  · rw [if_pos h, if_pos (e.1 h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (e.2 h')), star_zero]
end PositivityTheory.KB.BlockInvariants
