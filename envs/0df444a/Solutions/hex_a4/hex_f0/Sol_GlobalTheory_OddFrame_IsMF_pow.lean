-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:02.507617+00:00
-- url     : https://prove2.me/submissions/ef2db9b2-c973-4451-9968-ec795d682e8d

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_OddFrame_IsMF_zero
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_OddFrame_IsMF_mul
import Theorems.hex_7a.hex_73.Thm_GlobalTheory_OddFrame_IsMF_one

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsMF Γ k f) (n : ℕ) :
    IsMF Γ (n * k) (f ^ n) := by
  induction n with
  | zero => simpa using IsMF.one Γ
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf (by push_cast; ring)
end IsMF
end GlobalTheory.OddFrame
