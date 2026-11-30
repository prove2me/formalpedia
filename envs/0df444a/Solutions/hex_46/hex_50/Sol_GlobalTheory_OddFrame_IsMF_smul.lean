-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:31.977175+00:00
-- url     : https://prove2.me/submissions/b521c1c7-92cd-4607-a322-efc28173a862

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsMF Γ k f) (c : ℂ) :
    IsMF Γ k (c • f) := by
  refine ⟨fun γ hγ => ?_, hf.2.1.const_smul c, fun x => ?_⟩
  · rw [ModularForm.SL_smul_slash, hf.1 γ hγ]
  · rw [ModularForm.SL_smul_slash]
    exact (hf.2.2 x).smul c
end IsMF
end GlobalTheory.OddFrame
