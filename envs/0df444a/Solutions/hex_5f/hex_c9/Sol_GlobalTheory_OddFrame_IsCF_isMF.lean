-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsCF.isMF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:04:16.234516+00:00
-- url     : https://prove2.me/submissions/1bc1fcea-031d-496c-956c-ec26f4962555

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
namespace IsCF
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (h : IsCF Γ k f) : IsMF Γ k f := ⟨h.1, h.2.1, fun x => (h.2.2 x).boundedAtFilter⟩
end IsCF
end GlobalTheory.OddFrame
