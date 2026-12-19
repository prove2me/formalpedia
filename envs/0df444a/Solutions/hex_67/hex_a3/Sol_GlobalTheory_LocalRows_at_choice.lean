-- Prove2me | solution 1 for GlobalTheory.LocalRows.at_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:33:11.961143+00:00
-- url     : https://prove2.me/submissions/b130df06-a034-42a3-9a71-4c68c111622c

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesOfSiegelWeil
import Definitions.hex_2a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsFinDimLink
import Definitions.hex_02.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeil
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtChoice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_eb.hex_ed.Thm_GlobalTheory_CarrierGap_offDiag
import Theorems.hex_6b.hex_de.Thm_GlobalTheory_LoopRowsByName_loopRows_of_rowsFinDim
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_St_swxs_of_siegelWeil
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_VolRatioFromSecondClause_volumeRatio
import Theorems.hex_8f.hex_c9.Thm_GlobalTheory_VolRatioFromSiegelWeil_volumeRatio
import Theorems.hex_c2.hex_bc.Thm_GlobalTheory_bothRowsFromSiegelWeil
import Theorems.hex_93.hex_18.Thm_GlobalTheory_rowNGP_of_siegelWeil
import Theorems.hex_7e.hex_51.Thm_GlobalTheory_rowsFinDim_link


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.Cp
open GlobalTheory GlobalTheory.LocalRows
namespace GlobalTheory.LocalRows
theorem _root_.solution (hSW : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent) (𝒜 : FamClass) (σ : RawSel Bundle 𝒜) :
    R1.H_sLp 𝒜 σ ∧ R1.H_sO 𝒜 σ ∧ R1.H_hTF 𝒜 := by
  let T : Formalism.L2.TSel (D3 3 𝒜) := fun Fm hc => (sel σ) Fm (d3_a hc)
  have hB := GlobalTheory.bothRowsFromSiegelWeil hSW (D3 3 𝒜) T
  have hL : R1.H_sLp 𝒜 σ :=
    GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim GlobalTheory.rowsFinDim_link (GlobalTheory.VolRatioFromSiegelWeil.volumeRatio hSW) (D3 3 𝒜) T _ (fun Fm hw => hw.2.2.1)
  exact ⟨hL, GlobalTheory.CarrierGap.offDiag (GlobalTheory.St.swxs_of_siegelWeil hSW) (GlobalTheory.rowNGP_of_siegelWeil hSW) GlobalTheory.rowsFinDim_link (D3 3 𝒜) _
    (fun Fm hc x hx h i => ((selS σ) Fm (d3_a hc) x hx h i).locTied) hB.1 hL, hB.2⟩
end GlobalTheory.LocalRows
