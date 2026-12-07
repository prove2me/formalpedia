-- Prove2me | solution 2 for GlobalTheory.T.section_orthogonal_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:31:15.726187+00:00
-- url     : https://prove2.me/submissions/eaa980c8-f39e-436d-859d-4ef4f675dbfa

import Mathlib
import Definitions.hex_5a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOrthogonalKernel
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_0a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOrthogonalKernelStatement
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_SteepMult_section1_mem_orthogonal_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N →
    ∀ (B : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N),
    Ψ ∈ ((filt M.act N k).comap (phiN M.act N (k + 1))).orthogonalBilin (formT (k + 1) B) →
    ∀ i g, section1 Ψ i g ∈ (LinearMap.ker (phiN M.act N 1)).orthogonalBilin (formT 1 B) := by
  first | exact @GlobalTheory.SteepMult.section1_mem_orthogonal_ker | exact GlobalTheory.SteepMult.section1_mem_orthogonal_ker | (intros; apply GlobalTheory.SteepMult.section1_mem_orthogonal_ker <;> assumption)
end _root_.GlobalTheory.T
