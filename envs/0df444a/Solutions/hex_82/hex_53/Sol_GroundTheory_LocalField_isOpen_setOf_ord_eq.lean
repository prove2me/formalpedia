-- Prove2me | solution 1 for GroundTheory.LocalField.isOpen_setOf_ord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T03:48:35.20682+00:00
-- url     : https://prove2.me/submissions/232bc147-10ba-4a12-be31-764b3ee67d00

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Theorems.hex_0e.hex_c1.Thm_GroundTheory_LocalField_setOf_ord_eq
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter Polynomial
open scoped WithZero nonZeroDivisors
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField
theorem _root_.solution (m : ℤ) : IsOpen {y : Kˣ | ord (y : K) = m} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [setOf_ord_eq hϖ]
  exact (isOpen_unitFiltrationUnits 0).preimage (Homeomorph.continuous _)
end GroundTheory.LocalField
