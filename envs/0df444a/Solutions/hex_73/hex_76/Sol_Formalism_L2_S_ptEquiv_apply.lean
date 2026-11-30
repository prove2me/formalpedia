-- Prove2me | solution 1 for Formalism.L2.S.ptEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:59.785361+00:00
-- url     : https://prove2.me/submissions/8339efe0-fd69-4ad5-b205-3bec7fcdea2c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S
open Formalism.BasicNotions
namespace Formalism.L2.S
theorem _root_.solution {K : Type*} [Zero K] {i : ℕ} (p : Formalism.MainNotions.S.Point K i) :
    (ptEquiv K i p).1 = ptList p := rfl
end Formalism.L2.S
