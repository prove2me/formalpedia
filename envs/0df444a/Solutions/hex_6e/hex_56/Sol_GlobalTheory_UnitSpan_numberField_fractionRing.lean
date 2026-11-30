-- Prove2me | solution 1 for GlobalTheory.UnitSpan.numberField_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:34.095513+00:00
-- url     : https://prove2.me/submissions/932b102c-6589-4824-a588-0886dfe68b29

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan
namespace GlobalTheory.UnitSpan
theorem _root_.solution (K : Type) [CommRing K] [IsDomain K] [CharZero K] [Module.Finite ℤ K] :
    NumberField (FractionRing K) := by
  haveI : @IsScalarTower ℤ ℚ (FractionRing K) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by rw [eq_intCast (algebraMap ℤ ℚ), map_intCast, eq_intCast])
  haveI : FiniteDimensional ℚ (FractionRing K) := Module.Finite.of_isLocalization ℤ K (nonZeroDivisors ℤ)
  exact {}
end GlobalTheory.UnitSpan
