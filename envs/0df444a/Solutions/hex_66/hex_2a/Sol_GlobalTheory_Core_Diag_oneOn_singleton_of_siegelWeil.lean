-- Prove2me | solution 1 for GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:33:05.560434+00:00
-- url     : https://prove2.me/submissions/a411123c-c5ed-46d0-8f82-d94bbc8671b7

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_e3.hex_13.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_Closed
import Definitions.hex_6b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepChoiceConstantsCOfSiegelWeilAtInfinity
import Definitions.hex_02.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeil
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfSiegelWeil
import Definitions.hex_2d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankOnePairsFamilyBoundsOfSiegelWeil
import Theorems.hex_e1.hex_a7.Thm_CompanionTheory_Lime_BM_uniqGap_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6c.hex_43.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_realObj_inInfinityX_jsz
import Theorems.hex_54.hex_39.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_realObj_inInfinityX_jsz
import Theorems.hex_15.hex_9c.Thm_Formalism_MainStatements_RowRest_bDat_theoremB_global
import Theorems.hex_45.hex_c7.Thm_GlobalTheory_Core_Diag_oneOn_singleton_of_siegelWeil_of_stepChoice
import Theorems.hex_15.hex_77.Thm_GlobalTheory_St_stepChoiceDataC_of_siegelWeil_inInfinity
import Theorems.hex_93.hex_18.Thm_GlobalTheory_rowNGP_of_siegelWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
namespace GlobalTheory.Core.Diag
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent →
      ∀ c : ℝ, GlobalTheory.Core.Diag.OneOn {c} true ∧ GlobalTheory.Core.Diag.OneOn {c} false :=
  fun h => oneOn_singleton_of_siegelWeil_of_stepChoice h
    (GlobalTheory.St.stepChoiceDataC_of_siegelWeil_inInfinity h (fun _ X u u' hg =>
      Formalism.L2.SG.RealObj.EnergyConvJ.BM.realObj_inInfinityX_jsz
        CompanionTheory.Lime.BM.uniqGap_holds hg X u u' 1 one_pos))
    Formalism.MainStatements.RowRest.bDat_theoremB_global (GlobalTheory.rowNGP_of_siegelWeil h)
end GlobalTheory.Core.Diag
