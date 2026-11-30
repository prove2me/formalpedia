-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:15.667963+00:00
-- url     : https://prove2.me/submissions/012a3482-4572-4e28-81ef-8f8739fe8613

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_OddFrame_IsMF_zero
import Theorems.hex_eb.hex_01.Thm_GlobalTheory_OddFrame_IsMF_add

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {ι : Type*} (t : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ t, IsMF Γ k (f i)) : IsMF Γ k (∑ i ∈ t, f i) := Finset.sum_induction _ (IsMF Γ k) (fun _ _ ha hb => ha.add hb) (IsMF.zero Γ k) hf
end IsMF
end GlobalTheory.OddFrame
