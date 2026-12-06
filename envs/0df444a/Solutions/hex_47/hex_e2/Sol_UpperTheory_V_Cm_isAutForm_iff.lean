-- Prove2me | solution 1 for UpperTheory.V.Cm.isAutForm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:13:21.244632+00:00
-- url     : https://prove2.me/submissions/9199ec6d-c15f-457c-8694-500fe7aa19b1

import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Definitions.hex_d3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetInterTranslateFinite
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_f8.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Theorems.hex_89.hex_aa.Thm_UpperTheory_V_Cm_kfin_of
import Theorems.hex_38.hex_c7.Thm_UpperTheory_V_Cm_level_of
import Theorems.hex_9b.hex_97.Thm_UpperTheory_V_Cm_isSmooth_of_level
import Theorems.hex_78.hex_c8.Thm_UpperTheory_V_Cm_growth_of
import Theorems.hex_33.hex_8d.Thm_UpperTheory_V_Cm_isKFinite_of
import Theorems.hex_0a.hex_6c.Thm_UpperTheory_V_Cm_hasModerateGrowth_of
import Theorems.hex_b3.hex_39.Thm_GlobalTheory_Dec_IsZEigen_isZFinite
import Theorems.hex_13.hex_80.Thm_GlobalTheory_Doubling_IsRightSmooth_isKFinite
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_d0.hex_77.Thm_GlobalTheory_SmoothForms_zfin_iff
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_12.hex_af.Thm_UpperTheory_V_Cm_zfin_iff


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
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (φ : Sm E a) : IsAutForm φ ↔ IsAutomorphicForm φ.1 :=
  ⟨fun h => ⟨h.left, isSmooth_of_level h.level, isKFinite_of h.level h.kfin, (zfin_iff φ).1 h.zfin,
      hasModerateGrowth_of h.left h.level h.growth⟩,
    fun h => ⟨h.isLeftInvariant, level_of h.isSmooth h.isKFinite, kfin_of h.isKFinite, (zfin_iff φ).2 h.isZFinite,
      growth_of h.hasModerateGrowth⟩⟩
end UpperTheory.V.Cm
