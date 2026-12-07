-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.firstEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:07.086827+00:00
-- url     : https://prove2.me/submissions/67b16b5f-6975-463f-b276-fcd9d1a00cd9

import Definitions.hex_48.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PadZeroMemNilradical
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Definitions.hex_bd.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PsiTContPer
import Theorems.hex_03.hex_c0.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_firstEq_of
import Theorems.hex_cc.hex_36.Thm_PositivityTheory_SiegelWeilFormula_Act_absConv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act
namespace PositivityTheory.SiegelWeilFormula.Act
theorem _root_.solution : FirstEq := C4.firstEq_of absConv
end PositivityTheory.SiegelWeilFormula.Act
