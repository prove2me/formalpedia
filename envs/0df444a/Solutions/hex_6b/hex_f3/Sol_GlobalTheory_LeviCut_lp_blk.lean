-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:01.386352+00:00
-- url     : https://prove2.me/submissions/cb1b0d31-5bf8-4377-a986-c4a252899f29

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
namespace GlobalTheory.LeviCut
theorem _root_.solution (r : ℕ) (μ : Fin r → ℕ) (hμ : Antitone μ) (c : ℕ)
    (hc : ∀ x ∈ dualWeyl ℤ r r μ, (c : ℤ) • x ∈ weyl ℤ r r le_rfl μ) (f g : MvPolynomial (Fin r × Fin r) ℤ)
    (hf : f ∈ dualWeyl ℤ r r μ) (hg : g ∈ dualWeyl ℤ r r μ) :
    ∃ z : ℤ, (c : ℚ) * fockQ (intQ r r f) (intQ r r g) = z * fockQ (hw ℚ le_rfl μ) (hw ℚ le_rfl μ) := by
  have h1 : intQ r r ((c : ℤ) • g) ∈ (weyl ℤ r r le_rfl μ).map (intQ r r) := Submodule.mem_map_of_mem (hc g hg)
  rw [GlobalTheory.StdDual.weylEqDualNabla r r le_rfl μ hμ] at h1
  obtain ⟨z, hz⟩ := h1.2 (intQ r r f) (Submodule.mem_map_of_mem hf)
  refine ⟨z, ?_⟩
  rw [← hz, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Formalism.CohomologicalDescent.LR.fock_smul_left, Formalism.CohomologicalDescent.LR.fock_symm (intQ r r g)]
  norm_cast
end GlobalTheory.LeviCut
