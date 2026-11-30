-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.first_partial_unit_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:47.881199+00:00
-- url     : https://prove2.me/submissions/e08edd4f-eaae-4ce1-a0ae-fff97b9c00b2

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_f9.hex_84.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData___C_l_5b00bc40aba5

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution : P.p 1 = C (l : O) * P.eps + P.u * X ^ l := by
  have h1 : P.p 1 = P.φ X := rfl
  have h2 : P.φ X = P.φ (X - C (l : O)) + C (l : O) := by rw [map_sub, P.φ_C_l]; ring
  rw [h1, h2, P.hφ0]
  unfold PhiData.eps
  have hl1 : (X : O⟦X⟧) ^ l = X * X ^ (l - 1) := by
    rw [← pow_succ']; congr 1; have := (Fact.out : l.Prime).one_lt; omega
  rw [hl1]; ring
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
