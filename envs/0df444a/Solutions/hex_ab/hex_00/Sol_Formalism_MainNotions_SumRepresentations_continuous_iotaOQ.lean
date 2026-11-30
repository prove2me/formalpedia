-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.continuous_iotaOQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:00:16.07905+00:00
-- url     : https://prove2.me/submissions/e134e449-9c29-47d2-936b-afacce08139f

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_2c.hex_ea.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_le_one
import Theorems.hex_92.hex_1c.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution : Continuous (iotaOQ N A i) := by
  apply continuous_of_continuousAt_zero (iotaOQ N A i)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (N.O i)
  have hlt := norm_iotaOQ_irreducible N A i hϖ
  unfold ContinuousAt
  rw [map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  have hU : ((IsLocalRing.maximalIdeal (N.O i) ^ n : Ideal _) : Set (N.O i)) ∈ nhds 0 :=
    ((isAdic_iff.mp (N.O_adic i)).1 n).mem_nhds (Ideal.zero_mem _)
  refine Filter.eventually_of_mem hU fun a ha => ?_
  rw [SetLike.mem_coe, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [dist_zero_right, map_mul, map_pow, norm_mul, norm_pow]
  calc ‖iotaOQ N A i b‖ * ‖iotaOQ N A i ϖ‖ ^ n ≤ 1 * ‖iotaOQ N A i ϖ‖ ^ n := by
        gcongr
        exact norm_iotaOQ_le_one N A i b
    _ < ε := by rw [one_mul]; exact hn
end Formalism.MainNotions.SumRepresentations
