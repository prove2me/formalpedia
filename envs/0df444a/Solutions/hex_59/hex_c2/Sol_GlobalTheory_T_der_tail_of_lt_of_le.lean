-- Prove2me | solution 1 for GlobalTheory.T.der_tail_of_lt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:40.562475+00:00
-- url     : https://prove2.me/submissions/723779e5-8d88-49bd-86ba-6c955147e6df

import Mathlib
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTailStatement
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_GLm_DerTail_der_tail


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
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (i m n : ℕ) (F : Gn g n → ℂ), i < m → m ≤ n → der ψ i (tail ψ m F) = der ψ i F := by
  first | exact @GlobalTheory.GLm.DerTail.der_tail | exact GlobalTheory.GLm.DerTail.der_tail | (intros; apply GlobalTheory.GLm.DerTail.der_tail <;> assumption)
end _root_.GlobalTheory.T
