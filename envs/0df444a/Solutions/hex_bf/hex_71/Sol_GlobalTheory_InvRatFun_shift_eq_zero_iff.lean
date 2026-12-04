-- Prove2me | solution 1 for GlobalTheory.InvRatFun.shift_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:45.496181+00:00
-- url     : https://prove2.me/submissions/614f5143-7951-4ed9-a02b-ed67f6c207f7

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_76.hex_4e.Thm_GlobalTheory_InvRatFun_leadingCoeff_shift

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
theorem _root_.solution (s : F ≃+* F) (t : F) (r : F[X]) : shift s t r = 0 ↔ r = 0 := by
  rw [← leadingCoeff_eq_zero, leadingCoeff_shift, map_eq_zero_iff _ s.injective,
    leadingCoeff_eq_zero]
end GlobalTheory.InvRatFun
