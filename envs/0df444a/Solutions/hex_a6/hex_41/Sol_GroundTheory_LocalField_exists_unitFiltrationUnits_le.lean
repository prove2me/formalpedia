-- Prove2me | solution 1 for GroundTheory.LocalField.exists_unitFiltrationUnits_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:39:55.93516+00:00
-- url     : https://prove2.me/submissions/2968c8da-8af6-4af1-95e8-39a613d42ef5

import Mathlib
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Theorems.hex_53.hex_cb.Thm_GroundTheory_LocalField_hasBasis_nhds_one_unitFiltrationUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter
open scoped WithZero
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {K}
namespace GroundTheory.LocalField
theorem _root_.solution {H : Subgroup Kˣ} (hH : IsOpen (H : Set Kˣ)) :
    ∃ n, unitFiltrationUnits K n ≤ H := by
  obtain ⟨n, -, hn⟩ :=
    hasBasis_nhds_one_unitFiltrationUnits.mem_iff.mp (hH.mem_nhds (Subgroup.one_mem H))
  exact ⟨n, hn⟩
end GroundTheory.LocalField
