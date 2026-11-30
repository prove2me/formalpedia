-- Prove2me | solution 1 for GlobalTheory.OddFrame.finiteIndex_of_Gamma_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:48:03.704607+00:00
-- url     : https://prove2.me/submissions/995f516b-3357-4c3e-a25e-a039513f5158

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
theorem _root_.solution {M : ℕ} {Γ : Subgroup SL(2, ℤ)} (hM : 0 < M)
    (h : CongruenceSubgroup.Gamma M ≤ Γ) : Γ.FiniteIndex := by
  have : NeZero M := ⟨hM.ne'⟩
  exact Subgroup.finiteIndex_of_le h
end GlobalTheory.OddFrame
