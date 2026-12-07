-- Prove2me | solution 1 for UpperTheory.V.Fb.isAutForm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:52.27523+00:00
-- url     : https://prove2.me/submissions/6945508d-b42d-4b46-b4a4-e435fb81420f

import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
import Definitions.hex_76.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightInfGLLeOpNorm
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Theorems.hex_c2.hex_d8.Thm_UpperTheory_V_Fb_kfin_of
import Theorems.hex_3c.hex_39.Thm_UpperTheory_V_Fb_level_of
import Theorems.hex_f2.hex_c8.Thm_UpperTheory_V_Fb_isSmooth_of_level
import Theorems.hex_be.hex_b5.Thm_UpperTheory_V_Fb_growth_of
import Theorems.hex_b3.hex_39.Thm_GlobalTheory_Dec_IsZEigen_isZFinite
import Theorems.hex_13.hex_80.Thm_GlobalTheory_Doubling_IsRightSmooth_isKFinite
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_d0.hex_77.Thm_GlobalTheory_SmoothForms_zfin_iff
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_72.hex_43.Thm_UpperTheory_V_Fb_zfin_iff
import Theorems.hex_50.hex_19.Thm_UpperTheory_isKFinite_totallyRealModel_of_isKFinite
import Theorems.hex_1b.hex_dc.Thm_UpperTheory_moderateGrowth_totallyRealModel_of_moderateGrowth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution (φ : TR.Sm E a) : TR.IsAutForm φ ↔ IsAutomorphicForm φ.1 :=
  ⟨fun h => ⟨h.left, isSmooth_of_level h.level, UpperTheory.isKFinite_totallyRealModel_of_isKFinite E a φ h.level h.kfin, (zfin_iff φ).1 h.zfin,
      UpperTheory.moderateGrowth_totallyRealModel_of_moderateGrowth E a φ h.left h.level h.growth⟩,
    fun h => ⟨h.isLeftInvariant, level_of h.isSmooth h.isKFinite, kfin_of h.isKFinite, (zfin_iff φ).2 h.isZFinite,
      growth_of h.hasModerateGrowth⟩⟩
end UpperTheory.V.Fb
