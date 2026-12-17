-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.multiplicity_formula_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:02.739304+00:00
-- url     : https://prove2.me/submissions/ccf17a32-cbd4-454b-851c-88fb4e4cc4c3

import Definitions.hex_5a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MultForOfCapCls
import Definitions.hex_ea.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliClassificationOfActionStatement
import Definitions.hex_09.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MultiplicityFormulaHolds
import Theorems.hex_f5.hex_21.Thm_GlobalTheory_T_capelli_classification_of_action
import Theorems.hex_37.hex_39.Thm_PositivityTheory_RgBcC_RealD_injective_decomposition_action_holds
import Theorems.hex_af.hex_b3.Thm_PositivityTheory_RgBcC_RealD_multFor_of_capCls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution : MultFor :=
  multFor_of_capCls (GlobalTheory.T.capelli_classification_of_action injective_decomposition_action_holds.2.2)
end PositivityTheory.RgBcC.RealD
