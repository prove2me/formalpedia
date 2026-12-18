-- Prove2me | solution 1 for GlobalTheory.Fc.RL.at_hDcPtG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:39:25.818607+00:00
-- url     : https://prove2.me/submissions/4bcd7485-6e8a-4690-a619-5a4275e01da6

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowConditionsAtCompanionFromReadings
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParameters
import Theorems.hex_b9.hex_05.Thm_GlobalTheory_Fc_RL_rowE_dcPt_linked
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_Fc_RL_At_of_row
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL
namespace GlobalTheory.Fc.RL
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP),
    RL.At (prmR N S Γ) R1.DecompositionConditionAtBundlePoints := by
  intro hL N S Γ
  exact At.of_row (RowE.row (rowE_dcPt_linked _ _))
end GlobalTheory.Fc.RL
