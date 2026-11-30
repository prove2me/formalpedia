-- Prove2me | solution 1 for GlobalTheory.GLm.MirStep.E_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:26.945995+00:00
-- url     : https://prove2.me/submissions/18b1b9e7-00cd-44b5-bd33-d98d955300c2

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace GlobalTheory.GLm.MirStep
theorem _root_.solution (h : Gn g m) (v) : ((E h v : Gn g (m + 1)) : Mt g (m + 1)) = Em (h : Mt g m) v := rfl
end GlobalTheory.GLm.MirStep
