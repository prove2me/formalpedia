-- Prove2me | solution 1 for Formalism.BasicNotions.factUnitNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:26:15.623219+00:00
-- url     : https://prove2.me/submissions/a3330634-ca39-45af-95f5-31da7d165848

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_a6.hex_36.Thm_Formalism_BasicNotions_sum_lw_e
import Theorems.hex_3e.hex_6a.Thm_Formalism_BasicNotions_finite_places_over
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
open Classical
namespace Formalism.BasicNotions
theorem _root_.solution : FactUnitNormalisation := by
  intro K _ _ p hp
  obtain ⟨S, hS⟩ := finite_places_over (K := K) p hp
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?h]
  · calc _ = ∑ w ∈ S, 2 * (lw K w * (eWL K w : ℝ)) :=
          Finset.sum_congr rfl fun w hw => by rw [if_pos ((hS w).mp hw), mul_assoc]
      _ = 2 * Real.log p := by rw [← Finset.mul_sum, sum_lw_e p hp S hS]
  · intro w hw
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, hS]
    by_contra h
    exact hw (if_neg h)
end Formalism.BasicNotions
