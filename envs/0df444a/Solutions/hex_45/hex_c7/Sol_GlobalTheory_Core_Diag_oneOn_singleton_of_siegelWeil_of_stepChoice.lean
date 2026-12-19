-- Prove2me | solution 1 for GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil_of_stepChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:23:17.499665+00:00
-- url     : https://prove2.me/submissions/a2cc865a-624a-4818-9e54-0ba1ec0f1d4e

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_13.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordsNonGenericEstimatesChainStatement
import Definitions.hex_30.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormalCountLineIntegralitySeparationStatement
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowGen1POfConstantsAndPoints
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfRows
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfSiegelWeil
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_9d.Thm_GlobalTheory_Core_Diag_oneOn_singleton_of_rows
import Theorems.hex_bb.hex_72.Thm_GlobalTheory_Core_One_rowGen1P_of_siegelWeil_of_points
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_St_swxs_of_siegelWeil
import Theorems.hex_5c.hex_c4.Thm_GlobalTheory_T_equalWords_nonGeneric_estimates_chain
import Theorems.hex_14.hex_13.Thm_GlobalTheory_T_normalCount_line_integrality_separation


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
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC →
      Formalism.L2.SG.Pf.BDat.StepThmBG → Formalism.L2.SG.RowsPos.RowNGP →
      ∀ c : ℝ, GlobalTheory.Core.Diag.OneOn {c} true ∧ GlobalTheory.Core.Diag.OneOn {c} false := by
  intro h hB hTB hN c
  have hT : GlobalTheory.SnPos.StepThmBGP := by
    intro Cg cb Cw cT CT C0 _ _ A
    obtain ⟨CB, h0, a, b, H⟩ := hTB Cg cb Cw cT CT C0 A
    exact ⟨CB, h0, a, b, fun C' Cl h1 h2 D large₂ X Y u _ => H C' Cl h1 h2 D large₂ X Y u⟩
  obtain ⟨_h1, _h2, h3, h4, h5, h6, _h7, _h8, _h9⟩ := GlobalTheory.T.equalWords_nonGeneric_estimates_chain
  have hG : GlobalTheory.Core.One.RowGen1P :=
    GlobalTheory.Core.One.rowGen1P_of_siegelWeil_of_points (GlobalTheory.St.swxs_of_siegelWeil h)
      GlobalTheory.T.normalCount_line_integrality_separation.1 GlobalTheory.T.normalCount_line_integrality_separation.2.1 GlobalTheory.T.normalCount_line_integrality_separation.2.2 h3 h4 h5 hB h6 hT
  exact ⟨oneOn_singleton_of_rows.1 hG c, oneOn_singleton_of_rows.2 hN c⟩
end GlobalTheory.Core.Diag
