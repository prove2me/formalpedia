-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.energyFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:03:05.599648+00:00
-- url     : https://prove2.me/submissions/c51efd31-6c8e-467c-b763-b3a6520f7a1f

import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_27.hex_90.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_StepThmBPinnedCOfN
import Definitions.hex_cb.hex_82.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ThmBFinal
import Definitions.hex_e3.hex_13.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_Closed
import Theorems.hex_e1.hex_a7.Thm_CompanionTheory_Lime_BM_uniqGap_holds
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a7.hex_f2.Thm_Formalism_L2_SG_Pf_MassDataPos_cooOf_pos
import Theorems.hex_1a.hex_23.Thm_Formalism_L2_SG_Pf_realObj_inNuX
import Theorems.hex_6c.hex_43.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_realObj_inInfinityX_jsz
import Theorems.hex_54.hex_39.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_realObj_inInfinityX_jsz
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.Pf
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
namespace Formalism.MainStatements.RowRest
theorem _root_.solution : EnergyFin := by
  intro D hG X u u' h
  have h1 := (EnergyConvJ.BM.realObj_inInfinityX_jsz CompanionTheory.Lime.BM.uniqGap_holds hG X u u' 1 one_pos).2.2
  rw [realObj_inNuX X u u' 1, h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (MassDataPos.cooOf_pos X u u')).ne'] at h1
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
end Formalism.MainStatements.RowRest
