-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.X_pow_mem_span_q_pow_l_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:11.463186+00:00
-- url     : https://prove2.me/submissions/ae16f422-e434-4ae1-9b8d-6789523787fb

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_91.hex_79.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_m5
import Theorems.hex_1d.hex_6e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_m5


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
theorem _root_.solution (A' s : ℕ) (hs : 1 ≤ s) :
    (X : O⟦X⟧) ^ (A' + s - 1) ∈ Ideal.span {(X - C (l : O)) ^ A', C (l : O) ^ s} := ContD.m5 X (X - C (l : O)) (C (l : O)) A' s hs
    (by rw [sub_sub_cancel]; exact Ideal.mem_span_singleton_self _)
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
