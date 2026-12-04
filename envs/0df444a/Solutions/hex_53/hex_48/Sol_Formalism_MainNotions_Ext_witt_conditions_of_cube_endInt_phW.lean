-- Prove2me | solution 1 for Formalism.MainNotions.Ext.witt_conditions_of_cube_endInt_phW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:28.635128+00:00
-- url     : https://prove2.me/submissions/aca52cb3-a2e3-4f18-8d7c-4ef6cad932e5

import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_40.hex_0c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstKernelRemainderOfLevelRestrictionOfLinPtW
import Definitions.hex_49.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetcutA
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
import Definitions.hex_87.hex_35.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ReadWHolds
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Theorems.hex_3e.hex_04.Thm_Formalism_MainNotions_Ext_firstGeometricCondition_of_properties
import Theorems.hex_30.hex_5f.Thm_Formalism_MainNotions_Ext_CutA_firstKernelRemainder_of_levelRestriction_of_linPtW
import Theorems.hex_ae.hex_22.Thm_Formalism_MainNotions_Ext_CutA_level_restriction_of_group_law_holds
import Theorems.hex_f0.hex_0b.Thm_Formalism_MainNotions_Ext_addInt_holds
import Theorems.hex_bf.hex_5e.Thm_Formalism_MainNotions_Ext_linPtW_holds
import Theorems.hex_57.hex_22.Thm_Formalism_MainNotions_Ext_stmt_PhDualW_holds
import Theorems.hex_ef.hex_f9.Thm_Formalism_MainNotions_Ext_stmt_SDiffW_holds
import Theorems.hex_d7.hex_85.Thm_Formalism_MainNotions_Ext_stmt_beW_holds
import Theorems.hex_63.hex_93.Thm_Formalism_MainNotions_GL3Theta_readW_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.GL3r7 Formalism.MainNotions.Ext.CutA
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : D7) (hc : cube D) (he : endInt D) (hOK : PhNormOK D) (hW : phW D) :
    beW D ∧ PhDualW D ∧ SDiffW D ∧ FirstKernelRemainder D := by
  obtain ⟨hB, -, hb, -, -, -, -, -, hd, hs, heW, -⟩ := firstGeometricCondition_of_properties D hc he hOK
  have ha := addInt_holds D
  have h1 := stmt_beW_holds D hW readW_holds ha heW hB hb
  have h2 := stmt_PhDualW_holds D hW readW_holds ha heW hd
  have h3 := stmt_SDiffW_holds D hW readW_holds ha heW hs
  exact ⟨h1, h2, h3, firstKernelRemainder_of_levelRestriction_of_linPtW level_restriction_of_group_law_holds linPtW_holds D hW ha heW h3 h2⟩
end Formalism.MainNotions.Ext
