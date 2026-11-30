-- Prove2me | solution 1 for GlobalTheory.GLm.inMir_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:10:04.106049+00:00
-- url     : https://prove2.me/submissions/29a7c76e-a688-4cd4-8119-473f77a5e797

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm
theorem _root_.solution (n : ℕ) : InMir (1 : Mt g n) := fun _ _ _ => rfl
end GlobalTheory.GLm
