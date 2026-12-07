-- Prove2me | solution 1 for GlobalTheory.T.conjugate_symplectic_character_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:25.117936+00:00
-- url     : https://prove2.me/submissions/e0f7c0d2-c0a6-4e3b-8d16-5d320b440887

import Mathlib
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateSymplecticCharacterExists
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_54.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateSymplecticCharacterExistsStatement
import Theorems.hex_fe.hex_60.Thm_GlobalTheory_HalfCsd_exists_unitary_csd_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ η : Formalism.L2.Host.HChar E, η.IsUnitary ∧ (CG.ofChar η).IsCsd ∧ ∀ τ : E →+* ℂ, ∃ k : ℤ, expo η τ = (k : ℂ) + 1 / 2 := by
  first | exact @GlobalTheory.HalfCsd.exists_unitary_csd_half | exact GlobalTheory.HalfCsd.exists_unitary_csd_half | (intros; apply GlobalTheory.HalfCsd.exists_unitary_csd_half <;> assumption)
end _root_.GlobalTheory.T
