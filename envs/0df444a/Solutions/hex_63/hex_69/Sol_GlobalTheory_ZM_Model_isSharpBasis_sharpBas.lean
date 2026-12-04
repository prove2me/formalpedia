-- Prove2me | solution 1 for GlobalTheory.ZM.Model.isSharpBasis_sharpBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:30.08279+00:00
-- url     : https://prove2.me/submissions/d2decc27-2a0a-400f-9154-f7739ae3ef9b

import Mathlib
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_ZM_Model_sum_halves
import Theorems.hex_7b.hex_17.Thm_GlobalTheory_ZM_Model_sharp_form
import Theorems.hex_bb.hex_84.Thm_GlobalTheory_w8_add_transpose_eq_e8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
variable (h : ℕ)
namespace GlobalTheory.ZM.Model
theorem _root_.solution : IsSharpBasis W8 (sharpBas h) := by
  intro i j
  rw [w8_add_transpose_eq_e8, sharp_form, sum_halves]
end GlobalTheory.ZM.Model
