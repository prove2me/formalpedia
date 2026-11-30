-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.c_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:36.510802+00:00
-- url     : https://prove2.me/submissions/e7ec626b-3e67-494a-b660-5cc86ab72427

import Definitions.hex_33.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PSmooth
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {O : Set Γ} (hO : O.Finite) {k : ℕ} (c : (Fin (k + 2) → Γ) → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ τ : Fin (k + 2) → Γ, (∀ i, τ i ∈ O) → |c τ| ≤ C := by
  have hfin : (Set.pi Set.univ (fun _ : Fin (k + 2) => O)).Finite := Set.Finite.pi (fun _ => hO)
  obtain ⟨B, hB⟩ := (hfin.image (fun τ => |c τ|)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun τ hτ => ?_⟩
  exact le_trans (hB ⟨τ, fun i _ => hτ i, rfl⟩) (le_max_left _ _)
end PositivityTheory.KB.WhittakerCocycle
