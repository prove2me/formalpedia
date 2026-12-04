-- Prove2me | solution 1 for GlobalTheory.InvRatFun.natDegree_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:09.262491+00:00
-- url     : https://prove2.me/submissions/cb138b0a-e8ce-4e50-976e-23181fd377a2

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_37.hex_8b.Thm_GlobalTheory_InvRatFun_shift_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InvRatFun
variable {F : Type} [Field F]
namespace GlobalTheory.InvRatFun
theorem _root_.solution (s : F ≃+* F) (t : F) (r : F[X]) :
    (shift s t r).natDegree = r.natDegree := by
  rw [shift_apply, natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map]
end GlobalTheory.InvRatFun
