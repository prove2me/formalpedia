-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.map_cycDegree_range_cycSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:42:43.119164+00:00
-- url     : https://prove2.me/submissions/3a027b09-3b77-47d0-97e9-ceb034c9d2ce

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_0d.hex_27.Thm_GroundTheory_Global_CyclotomicSymbol_range_cycSymbol
import Theorems.hex_1a.hex_1a.Thm_GroundTheory_Global_CyclotomicSymbol_cycDegree_comp_cycRestrict
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution :
    (cycSymbol K).range.map cycDegree = K.1.fixingSubgroup.map degree := by
  rw [range_cycSymbol, Subgroup.map_map, cycDegree_comp_cycRestrict]
end GroundTheory.Global.CyclotomicSymbol
