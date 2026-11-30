-- Prove2me | solution 1 for GlobalTheory.GLm.Shuffle.key_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:51:40.520748+00:00
-- url     : https://prove2.me/submissions/2b50f57b-12ce-4fbf-8eb2-f8b81704d8fa

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_a0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueShuffle
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Formalism.L2.DIV GlobalTheory.FinGL.Bruhat
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Shuffle
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace GlobalTheory.GLm.Shuffle
theorem _root_.solution (S : Fin n → Prop) : Function.Injective (key S) := by
  intro r s h
  have := r.2; have := s.2
  unfold key at h
  apply Fin.ext
  split_ifs at h <;> omega
end GlobalTheory.GLm.Shuffle
