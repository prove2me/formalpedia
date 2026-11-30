-- Prove2me | solution 1 for Reformulated.AutPerF.AcrisZero.ker_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:53:16.329334+00:00
-- url     : https://prove2.me/submissions/30320805-8162-404e-ae6f-7ba455c25f83

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Theorems.hex_b1.hex_03.Thm_Reformulated_AutPerF_BdRPlus_theta_eq_zero_iff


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
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v w
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
variable [IsDomain R] [CharZero R] [IsDomain S] [CharZero S]
open Reformulated.AutPerF.AcrisZero
namespace Reformulated.AutPerF.AcrisZero
theorem _root_.solution : RingHom.ker (theta p R) = pdIdeal p R :=
  Ideal.ext theta_eq_zero_iff
end Reformulated.AutPerF.AcrisZero
