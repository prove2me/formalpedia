-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:47:23.643655+00:00
-- url     : https://prove2.me/submissions/b3541500-a5a8-464a-aee9-02cf0c46cd4f

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_XAddOneMonic
import Theorems.hex_f6.hex_e9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ)
variable (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
include hlm
variable {F : Type} [CommRing F] [Algebra O F]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
theorem _root_.solution {x : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0) :
    evR p m hlm hx PowerSeries.X = x := by
  have h := evR_coe p m hlm hx (Polynomial.X : Polynomial O)
  rwa [Polynomial.coe_X, Polynomial.aeval_X] at h
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
