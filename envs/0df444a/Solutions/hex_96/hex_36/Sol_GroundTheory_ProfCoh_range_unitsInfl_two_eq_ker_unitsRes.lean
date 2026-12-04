-- Prove2me | solution 1 for GroundTheory.ProfCoh.range_unitsInfl_two_eq_ker_unitsRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:18:19.844165+00:00
-- url     : https://prove2.me/submissions/ed702e13-ab28-4500-8df7-e1ffe0f654e1

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Theorems.hex_7b.hex_61.Thm_GroundTheory_ProfCoh_unitsRes_eq
import Theorems.hex_1b.hex_04.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galFixing
import Theorems.hex_9a.hex_c7.Thm_GroundTheory_ProfCoh_unitsInfl_eq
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
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    LinearMap.range (unitsInfl K F M 2).hom = LinearMap.ker (unitsRes K F M 2).hom := by
  have hsurj : Function.Surjective (galQuotientCohomologyIso K F M 2).hom.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hinj : Function.Injective (galFixingCohomologyIso K F M 2).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [unitsInfl_eq, unitsRes_eq, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.2 hsurj, Submodule.map_top, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.2 hinj, Submodule.comap_bot]
  exact GroundTheory.GroupCoh.range_inflation_two_eq_ker_restriction (A := galUnits.{u} K M)
    (S := galFixing K F M) (isZero_groupCohomology_one_galFixing K F M)
end GroundTheory.ProfCoh
