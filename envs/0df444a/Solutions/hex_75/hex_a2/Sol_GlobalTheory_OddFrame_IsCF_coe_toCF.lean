-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsCF.coe_toCF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:51.373529+00:00
-- url     : https://prove2.me/submissions/48c5cfd5-1454-4003-a4ea-75c3fbdde9c3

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (h : IsCF Γ k f) :
    ⇑h.toCF = f := rfl
end IsCF
end GlobalTheory.OddFrame
