-- Prove2me | solution 2 for Reformulated.AutPerF.tateModule.smul_ofMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:58.827379+00:00
-- url     : https://prove2.me/submissions/ab0bedca-4e7e-406c-a26c-8dba54ab2dbd

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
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
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
open Reformulated.AutPerF.tateModule
open Tilt
theorem solution (a : ℤ_[p]) (η : tateModule p R) :
    a • Additive.ofMul η = Additive.ofMul (padicPow η a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
