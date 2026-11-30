-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.eq_zero_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:45.664298+00:00
-- url     : https://prove2.me/submissions/a7313b40-54e8-47da-a7fe-0de816cf4406

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsMF
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f)
    (hk : k < 0) : f = 0 := by
  have h0 := ModularForm.isZero_of_neg_weight hk h.toMF
  rw [← h.coe_toMF, h0]
  rfl
end IsMF
end GlobalTheory.OddFrame
