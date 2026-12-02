-- Prove2me | solution 1 for GroundTheory.Global.continuous_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:40.243157+00:00
-- url     : https://prove2.me/submissions/64a2b59c-04b6-49ea-b3ee-8a04bf82feac

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_bc.hex_ad.Def_GroundTheory_GlobalFields_NormResidueSymbol_AbstractUnique
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Theorems.hex_6d.hex_eb.Thm_GroundTheory_Global_continuous_infiniteLocalSymbol
import Theorems.hex_f6.hex_d0.Thm_GroundTheory_Global_continuous_localSymbol
import Theorems.hex_22.hex_a7.Thm_GroundTheory_Global_eventually_units_le_ker_localSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
attribute [local instance] galCommGroup
variable {K}
namespace GroundTheory.Global
theorem _root_.solution : Continuous (ideleSymbol K L) :=
  IdeleMap.continuous_ideleMap (G := L ≃ₐ[K] L) (fun v ↦ localSymbol L v) (fun w ↦ infiniteLocalSymbol L w)
    (eventually_units_le_ker_localSymbol L) (fun v ↦ continuous_localSymbol L v)
    (fun w ↦ continuous_infiniteLocalSymbol L w)
end GroundTheory.Global
