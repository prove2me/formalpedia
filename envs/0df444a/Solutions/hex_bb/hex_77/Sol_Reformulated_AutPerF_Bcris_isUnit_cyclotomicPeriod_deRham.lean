-- Prove2me | solution 1 for Reformulated.AutPerF.Bcris.isUnit_cyclotomicPeriod_deRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:16.476799+00:00
-- url     : https://prove2.me/submissions/8ffb9db0-bf42-4d2a-9140-4d6434d70793

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_14.hex_a1.Thm_Reformulated_AutPerF_Bcris_isUnit_logTeich
import Theorems.hex_63.hex_4e.Thm_Reformulated_AutPerF_isPrimitive_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
namespace Reformulated.AutPerF
namespace Bcris
theorem _root_.solution : IsUnit (Bcris.t p R) := Bcris.isUnit_logTeich (isPrimitive_eps p R)
end Bcris
end Reformulated.AutPerF
