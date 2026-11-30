-- Prove2me | solution 1 for GlobalTheory.Shin.galAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:28.502742+00:00
-- url     : https://prove2.me/submissions/6c6e5072-216c-4984-b71c-8f68afb232bf

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
namespace GlobalTheory.Shin
theorem _root_.solution (n : ℕ) (t : F' ≃ₐ[F] F') (x : GL (Fin n) F') :
    galAct F F' n t x = gal (t : F' →+* F') n x := rfl
end GlobalTheory.Shin
