-- Prove2me | solution 1 for GlobalTheory.Mem.Top.RecAtG.imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:48.78438+00:00
-- url     : https://prove2.me/submissions/4f41a9d1-5ca6-4325-85c9-a8a5530e20c7

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top
namespace RecAtG
theorem _root_.solution {QL QL' : ∀ (_ : Ctx) (D : D7), Lay D → Prop} (h : RecAtG QL)
    (hQ : ∀ (K : Ctx) (C5 c6 Cb : ℝ) (D : D7) (Y : Lay D), K.Good C5 c6 Cb → Over D K.P K.Lv → RecOK K.s K.C K.cD D →
      LedOK K.s K.C K.cD K.ch Y K.a K.b → LocalQuadraticParts.TWAt D Y.nch Y.xd → QL K D Y → QL' K D Y) : RecAtG QL' :=
  EvG.imp h fun K C5 c6 Cb hK ⟨D, Y, g1, g2, g3, g4, g5⟩ => ⟨D, Y, g1, g2, g3, g4, hQ K C5 c6 Cb D Y hK g1 g2 g3 g4 g5⟩
end RecAtG
end GlobalTheory.Mem.Top
