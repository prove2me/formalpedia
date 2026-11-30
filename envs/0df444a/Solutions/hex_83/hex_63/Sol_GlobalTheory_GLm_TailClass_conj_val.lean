-- Prove2me | solution 1 for GlobalTheory.GLm.TailClass.conj_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:49.434778+00:00
-- url     : https://prove2.me/submissions/5c2b7498-4a4b-49bd-b15e-fea83aba8dc1

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TailClass
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {m k : ℕ}
namespace GlobalTheory.GLm.TailClass
theorem _root_.solution (p : Gn g m) (x : Gn g (m + k)) :
    ((dG k p * x * (dG k p)⁻¹ : Gn g (m + k)) : Mt g (m + k)) =
      dM k (p : Mt g m) * (x : Mt g (m + k)) * dM k ((p⁻¹ : Gn g m) : Mt g m) := rfl
end GlobalTheory.GLm.TailClass
