-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_insert_binomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:33:49.251967+00:00
-- url     : https://prove2.me/submissions/9340770e-a744-4156-8641-6baf0c2e14a7

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
import Theorems.hex_4e.hex_49.Thm_Formalism_MainNotions_G_GLWeightTheory_singleConjugation_pow_apply
import Theorems.hex_2e.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirConjugation_eq_sum_single
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_singleConjugation_commute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c i : Fin n) (s : Finset (Fin n)) (his : i ∉ s)
    (hi : i ≠ c) (hs : ∀ j ∈ s, j ≠ c) (q : ℕ) :
    casimirPower E c (insert i s) q =
      ∑ k ∈ range (q + 1), (q.choose k) • ((E c i) ^ k * (casimirPower E c s (q - k) * (E i c) ^ k)) := by
  have hc : Commute (singleConjugation E c i) (casimirConjugation E c s) := by
    rw [casimirConjugation_eq_sum_single]
    exact Commute.sum_right _ _ _ fun j hj => singleConjugation_commute hE c i j hi (hs j hj)
  unfold casimirPower
  rw [casimirConjugation_eq_sum_single E c (insert i s), Finset.sum_insert his, ← casimirConjugation_eq_sum_single, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, map_nsmul,
    singleConjugation_pow_apply]
end Formalism.MainNotions.G.GLWeightTheory
