-- Prove2me | solution 2 for P2M_GlobalTheory_AdicMaps_factorPow_eval__e77610025245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:27:25.173401+00:00
-- url     : https://prove2.me/submissions/5241915b-eada-494c-a45a-85db5dde3e23

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_8e.hex_63.Thm_P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c
import Theorems.hex_8e.hex_63.Thm_P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c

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
theorem _root_.solution (I : Ideal R) {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  first
  | exact (P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c _ _ _ I m n hle x)
  | (intros; exact (P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c _ _ _ I m n hle x))
  | (apply P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c <;> first | assumption | infer_instance)
