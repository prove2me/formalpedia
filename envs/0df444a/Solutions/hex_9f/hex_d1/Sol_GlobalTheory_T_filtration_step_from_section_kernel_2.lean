-- Prove2me | solution 2 for GlobalTheory.T.filtration_step_from_section_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:44.113586+00:00
-- url     : https://prove2.me/submissions/82a0be1d-6955-47ea-bc6b-b3b957631e83

import Mathlib
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernelStatement
import Theorems.hex_18.hex_68.Thm_GlobalTheory_PositionRel_position_rel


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
theorem _root_.solution : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N → ∀ (k : ℕ) (i : Fin (k + 1))
    (Ψ : (Fin (k + 1) → NC R S) → N), (∀ g, phiN M.act N 1 (section1 Ψ i g) = 0) →
    phiN M.act N (k + 1) Ψ ∈ filt M.act N k := by
  first | exact @GlobalTheory.PositionRel.position_rel | exact GlobalTheory.PositionRel.position_rel | (intros; apply GlobalTheory.PositionRel.position_rel <;> assumption)
end _root_.GlobalTheory.T
