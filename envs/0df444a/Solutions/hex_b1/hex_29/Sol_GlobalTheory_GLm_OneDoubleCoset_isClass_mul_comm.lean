-- Prove2me | solution 1 for GlobalTheory.GLm.OneDoubleCoset.isClass_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:25.109586+00:00
-- url     : https://prove2.me/submissions/2772b444-690c-4110-812d-67420ccf95b6

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCoset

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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OneDoubleCoset
variable {G : Type} [Group G] [Fintype G]
omit [Fintype G]
namespace GlobalTheory.GLm.OneDoubleCoset
theorem _root_.solution {φ : G → ℂ} (hφ : IsClass φ) (x y : G) : φ (x * y) = φ (y * x) := by
  have := hφ (y * x) x
  rw [← this]; congr 1; group
end GlobalTheory.GLm.OneDoubleCoset
