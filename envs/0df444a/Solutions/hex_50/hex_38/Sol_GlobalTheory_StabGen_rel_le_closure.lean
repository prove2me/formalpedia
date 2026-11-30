-- Prove2me | solution 1 for GlobalTheory.StabGen.rel_le_closure
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T04:58:54.872974+00:00
-- url     : https://prove2.me/submissions/2656e58a-4760-4d80-aa3b-ca37215d44a5

import Definitions.hex_30.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOver
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetGeneratingOperatorStableBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabGen
open GlobalTheory.TensHead
variable {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.StabGen
theorem _root_.solution (Op : Set (Module.End ℂ M)) (Rel : Submodule ℂ M) (S : Set M) :
    Rel ≤ stabClosure Op Rel S :=
  le_sInf fun _ hN => hN.1
end GlobalTheory.StabGen
