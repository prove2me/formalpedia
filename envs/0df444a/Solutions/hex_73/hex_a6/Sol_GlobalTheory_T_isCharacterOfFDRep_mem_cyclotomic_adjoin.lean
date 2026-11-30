-- Prove2me | solution 1 for GlobalTheory.T.isCharacterOfFDRep_mem_cyclotomic_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:14:21.28063+00:00
-- url     : https://prove2.me/submissions/d416033c-b112-49ab-9d3e-687e467376d0

import Mathlib
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoin
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_4a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoinStatement
import Theorems.hex_18.hex_71.Thm_GlobalTheory_GLm_isChar_mem_adjoin_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [Fintype G] (χ : G → ℂ) (N : ℕ), 0 < N → Nat.card G ∣ N → IsChar χ → ∀ x, χ x ∈ IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))} := by
  first | exact @GlobalTheory.GLm.isChar_mem_adjoin_exp | exact GlobalTheory.GLm.isChar_mem_adjoin_exp | (intros; apply GlobalTheory.GLm.isChar_mem_adjoin_exp <;> assumption)
end _root_.GlobalTheory.T
