-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.splitModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:57.540832+00:00
-- url     : https://prove2.me/submissions/087291f0-68ce-4ecc-93c8-cd0690a916a0

import Definitions.hex_23.hex_63.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstInv
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_ae.hex_7f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstSplit
import Theorems.hex_26.hex_5d.Thm_GlobalTheory_ThK_Dbl_TC_splitModel_of
import Theorems.hex_5d.hex_b8.Thm_PositivityTheory_KCo_dictionary_extended


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK.Dbl.TC
theorem _root_.solution : SplitModel := splitModel_of PositivityTheory.KCo.dictionary_extended
end GlobalTheory.ThK.Dbl.TC
