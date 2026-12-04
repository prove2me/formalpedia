-- Prove2me | solution 2 for P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:30:34.826152+00:00
-- url     : https://prove2.me/submissions/bba9b1ca-67e5-4fb0-b5a6-b884bd0e9cab

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_f5.hex_14.Thm_P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8
import Theorems.hex_f5.hex_14.Thm_P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AdicMaps
open Formalism
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
theorem _root_.solution (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ)
    (x : AdicCompletion I R) (r : R) (h : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ J n (adicMap I J f hf x) = Ideal.Quotient.mk _ (f r) := by
  first
  | exact (P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8 _ _ _ _ _ _ I J f hf n x r _)
  | (intros; exact (P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8 _ _ _ _ _ _ I J f hf n x r _))
  | (apply P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8 <;> first | assumption | infer_instance)
