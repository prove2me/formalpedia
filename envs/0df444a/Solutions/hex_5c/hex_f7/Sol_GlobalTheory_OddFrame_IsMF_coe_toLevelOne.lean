-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.coe_toLevelOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:04.326096+00:00
-- url     : https://prove2.me/submissions/3a27a54f-0ae7-409f-94f2-867d907281ad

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
theorem _root_.solution {k : ℤ} {f : ℍ → ℂ} (h : IsMF ⊤ k f) : ⇑h.toLevelOne = f := rfl
end IsMF
end GlobalTheory.OddFrame
