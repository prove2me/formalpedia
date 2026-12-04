-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:18:08.806822+00:00
-- url     : https://prove2.me/submissions/3272acb0-682f-40d2-bae6-7bfa7b4be9e4

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Theorems.hex_d2.hex_09.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_res_galUnits
import Theorems.hex_f0.hex_88.Thm_GroundTheory_GroupCoh_inflation_two_injective
import Theorems.hex_b0.hex_36.Thm_GroundTheory_GroupCoh_range_inflation_two_eq_ker_restriction
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (N : Subgroup Gal(L/K)) [N.Normal]
    (hLE : Nat.card (groupCohomology (galUnits.{u} (fixedField N) L) 2) ∣
      Module.finrank (fixedField N) L)
    (hEK : Nat.card (groupCohomology (galUnits.{u} K (fixedField N)) 2) ∣
      Module.finrank K (fixedField N)) :
    Nat.card (groupCohomology (galUnits.{u} K L) 2) ∣ Module.finrank K L := by
  have h1 := isZero_groupCohomology_one_res_galUnits (K := K) (L := L) N
  have hinj := GroundTheory.GroupCoh.inflation_two_injective (A := galUnits.{u} K L) (S := N) h1
  have hex := GroundTheory.GroupCoh.range_inflation_two_eq_ker_restriction (A := galUnits.{u} K L) (S := N) h1
  set res := (GroundTheory.GroupCoh.restriction (galUnits.{u} K L) N 2).hom
  set infl := (GroundTheory.GroupCoh.inflation (galUnits.{u} K L) N 2).hom

  have hcard : Nat.card (groupCohomology (galUnits.{u} K L) 2) =
      Nat.card (LinearMap.range res) * Nat.card (LinearMap.ker res) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker res),
      Nat.card_congr (LinearMap.quotKerEquivRange res).toEquiv, mul_comm]

  have hker : Nat.card (LinearMap.ker res) =
      Nat.card (groupCohomology (galUnits.{u} K (fixedField N)) 2) := by
    rw [← hex, ← Nat.card_congr (LinearEquiv.ofInjective infl hinj).toEquiv]
    exact Nat.card_congr (groupCohomologyQuotientGalUnitsIso (openNormalOfNormal N) 2).toLinearEquiv.toEquiv

  have hrange : Nat.card (LinearMap.range res) ∣
      Nat.card (groupCohomology (galUnits.{u} (fixedField N) L) 2) := by
    rw [← Nat.card_congr (groupCohomologyResGalUnitsIso N 2).toLinearEquiv.toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card (LinearMap.range res).toAddSubgroup
  rw [hcard, hker, ← Module.finrank_mul_finrank K (fixedField N) L, mul_comm (Module.finrank K _)]
  exact Nat.mul_dvd_mul (hrange.trans hLE) hEK
end GroundTheory.ProfCoh
