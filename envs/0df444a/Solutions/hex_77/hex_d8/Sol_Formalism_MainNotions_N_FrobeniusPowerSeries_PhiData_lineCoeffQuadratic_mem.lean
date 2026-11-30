-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.lineCoeffQuadratic_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:12.253554+00:00
-- url     : https://prove2.me/submissions/bad69eb2-2d8d-4a9b-9e4f-6304b7b5218c

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_10.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_mem_span_C_pow_X_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (B y : ℕ) (hB : 1 ≤ B) (hy : 1 ≤ y) :
    P.p 1 ^ y ∈ Ideal.span {C (l : O) ^ (y + 1 - (B + l - 1) / l), (X : O⟦X⟧) ^ B} :=
  ContPA.p1_pow_mem_span_C_pow_X_pow P.first_partial_unit_eq_exp y B
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
