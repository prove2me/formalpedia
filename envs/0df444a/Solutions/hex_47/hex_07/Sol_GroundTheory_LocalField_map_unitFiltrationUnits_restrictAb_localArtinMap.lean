-- Prove2me | solution 1 for GroundTheory.LocalField.map_unitFiltrationUnits_restrictAb_localArtinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:18:46.722364+00:00
-- url     : https://prove2.me/submissions/91b1206d-0289-442b-a62d-a3e73cf61675

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_73.hex_cf.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_lubinTateField_sup
import Theorems.hex_fd.hex_b2.Thm_GroundTheory_LocalField_restrictAb_eq_restrictAut_comp
import Theorems.hex_89.hex_35.Thm_GroundTheory_LocalField_exists_le_lubinTateField_sup
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_dd.hex_23.Thm_GroundTheory_LocalField_isAbelianGalois_lubinTateField_sup
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut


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
open ValuativeRel GroundTheory.LocalField.FormalGroup GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (n : ℕ) :
    (unitFiltrationUnits K n).map
        ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)) =
      upperRamificationGroup K L n := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  obtain ⟨π, hπ, k, E, hk, hE, hLM⟩ := exists_le_lubinTateField_sup L (Ω := Ω)
  have := hE.1
  have := hE.isGalois
  have := isAbelianGalois_lubinTateField_sup hπ (isLubinTateSeries_ltPoly π) hk hE
  rw [restrictAb_eq_restrictAut_comp hLM (le_maximalAbelianExtension _), MonoidHom.comp_assoc,
    ← Subgroup.map_map, map_unitFiltrationUnits_lubinTateField_sup hπ (isLubinTateSeries_ltPoly π) hk hE,
    map_upperRamificationGroup_restrictAut hLM]
end GroundTheory.LocalField
