-- Prove2me | solution 1 for GroundTheory.Global.finite_support_localConductorExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:33.416672+00:00
-- url     : https://prove2.me/submissions/a4847fb7-c3af-4e9a-80ad-9adafec8a985

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Theorems.hex_d1.hex_ac.Thm_GroundTheory_Global_unitsLevel_le_ker_localSymbol_iff
import Theorems.hex_22.hex_a7.Thm_GroundTheory_Global_eventually_units_le_ker_localSymbol
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero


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
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution :
    (support (localConductorExponent (K := K) L)).Finite := by
  have h := eventually_units_le_ker_localSymbol (K := K) L
  refine (Filter.eventually_cofinite.1 h).subset fun v hv ↦ ?_
  intro hu
  apply hv
  rw [← Nat.le_zero, ← unitsLevel_le_ker_localSymbol_iff, unitsLevel_zero]
  exact hu
end GroundTheory.Global
