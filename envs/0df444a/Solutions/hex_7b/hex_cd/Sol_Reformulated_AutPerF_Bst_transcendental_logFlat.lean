-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.transcendental_logFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:01.446697+00:00
-- url     : https://prove2.me/submissions/a5872656-b537-470f-b701-fb6fa750d159

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period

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
open Reformulated.AutPerF.Bst
open Polynomial
variable [IsDomain R] [CharZero R] [ValuationRing R]
namespace Reformulated.AutPerF.Bst
theorem _root_.solution (ϖ : PFlat p R) : Transcendental (Bcris p R) (logFlat ϖ) :=
  transcendental_iff_injective.2 (polynomialEquiv ϖ).injective
end Reformulated.AutPerF.Bst
