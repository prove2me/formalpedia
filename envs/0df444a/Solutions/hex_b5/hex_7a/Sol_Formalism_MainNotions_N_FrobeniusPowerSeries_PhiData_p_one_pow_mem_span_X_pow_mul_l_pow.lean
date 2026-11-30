-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_one_pow_mem_span_X_pow_mul_l_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:17.411259+00:00
-- url     : https://prove2.me/submissions/8ea9a012-1d57-4633-9ba8-daaede68e9ae

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_91.hex_79.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_m5
import Theorems.hex_1d.hex_6e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_m5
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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (A' s : ℕ) (hs : 1 ≤ s) :
    P.p 1 ^ (A' + s - 1) ∈ Ideal.span {(X : O⟦X⟧) ^ (l * A'), C (l : O) ^ s} := by
  have hl := (Fact.out : Nat.Prime l).one_lt
  have hp1 : P.p 1 = P.φ X := rfl
  have hφX : P.φ X = C (l : O) + P.u * (X - C (l : O)) * X ^ (l - 1) := by
    have h := P.hφ0
    rw [map_sub, P.φ_C_l] at h
    linear_combination h
  have hl1 : (X : O⟦X⟧) ^ l = X * X ^ (l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hl.le]
  have hmem : P.p 1 - P.u * X ^ l ∈ Ideal.span {C (l : O)} := by
    rw [hp1, hφX, Ideal.mem_span_singleton']
    exact ⟨1 - P.u * X ^ (l - 1), by rw [hl1]; ring⟩
  have hm := ContD.m5 (P.p 1) (P.u * X ^ l) (C (l : O)) A' s hs hmem
  refine Ideal.span_le.2 ?_ hm
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, Ideal.subset_span (by simp)⟩
  rw [mul_pow, ← pow_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
