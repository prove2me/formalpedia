-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:50.48429+00:00
-- url     : https://prove2.me/submissions/294e985d-704d-4e82-a98d-d5706ce08fc8

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsMF
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) : IsMF Γ 0 1 := by
  refine ⟨fun γ _ => ModularForm.is_invariant_one γ, mdifferentiable_const, fun x => ?_⟩
  rw [ModularForm.is_invariant_one]
  exact Filter.const_boundedAtFilter _ (1 : ℂ)
end IsMF
end GlobalTheory.OddFrame
