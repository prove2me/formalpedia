-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:03.801812+00:00
-- url     : https://prove2.me/submissions/ab2e1e3e-89b9-41c5-9883-c7d24ead490e

import Definitions.hex_a8.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelW
import Definitions.hex_b7.hex_0d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInvAlt
import Definitions.hex_fc.hex_60.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_EmbQMapApply
import Definitions.hex_69.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_EDApply
import Definitions.hex_0e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegelSmall
import Theorems.hex_82.hex_50.Thm_PositivityTheory_SiegelWeilFormula_Ald_chartFacts
import Theorems.hex_b1.hex_e2.Thm_PositivityTheory_SiegelWeilFormula_Ald_modelEx_wired
import Theorems.hex_a2.hex_62.Thm_PositivityTheory_SiegelWeilFormula_Ald_partCharInv
import Theorems.hex_d1.hex_a6.Thm_PositivityTheory_SiegelWeilFormula_Ldexa_sDarb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution (hG : SiegelSmall) (hS : SmallS) : ModelEx :=
  modelEx_wired PositivityTheory.SiegelWeilFormula.Ldexa.sDarb partCharInv chartFacts hG hS
end PositivityTheory.SiegelWeilFormula.Ald
