-- Prove2me | solution 1 for GlobalTheory.CosetEval.evHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:50.176975+00:00
-- url     : https://prove2.me/submissions/328b3f5d-4d8a-4196-8b26-9b6004a652ac

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPointSlashEvaluationsIndependentGamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.CosetEval
namespace GlobalTheory.CosetEval
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (x : SL(2, ℤ)) (τ : ℍ) (p : mfMonoid Γ) :
    evHom Γ x τ p = (p.1.2 ∣[Multiplicative.toAdd p.1.1] x) τ := rfl
end GlobalTheory.CosetEval
