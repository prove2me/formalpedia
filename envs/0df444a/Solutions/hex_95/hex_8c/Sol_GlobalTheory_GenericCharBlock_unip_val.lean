-- Prove2me | solution 1 for GlobalTheory.GenericCharBlock.unip_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:59:00.185696+00:00
-- url     : https://prove2.me/submissions/fe295cd7-ffaf-46d2-962d-1ef1ab45cf0e

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GenericCharBlock
theorem _root_.solution (Q : Matrix ι ι K) (h : Q * Q = 0) (y : K) :
    (unip Q h y).val = 1 + y • Q := rfl
end GlobalTheory.GenericCharBlock
