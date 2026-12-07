-- Prove2me | solution 2 for Reformulated.AutPerF.Bst.polynomialEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:39:11.261002+00:00
-- url     : https://prove2.me/submissions/493f6805-2c7d-4f45-9abb-29ea1da1351f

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
theorem solution (ϖ : PFlat p R) (f : (Bcris p R)[X]) :
    polynomialEquiv ϖ f = aeval (logFlat ϖ) f := by 
  rfl
