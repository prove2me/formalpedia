-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPoly_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:08.824263+00:00
-- url     : https://prove2.me/submissions/935375c7-abc4-4a28-bb42-eaf3ef79e231

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly
import Theorems.hex_68.hex_6f.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_integer_le_one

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
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {z : L} (hz : valuation L z < 1) :
    valuation L (aeval z ((ltPoly π).map (algebraMap 𝒪[K] K))) < 1 := by
  have hq := one_lt_card_residueField' K
  rw [aeval_ltPoly]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_integer_le_one π)) hz
  · rw [map_pow]
    exact pow_lt_one₀ zero_le hz (by omega)
end GroundTheory.LocalField.FormalGroup
