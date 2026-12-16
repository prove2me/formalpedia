-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.gIdil_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:12:40.183873+00:00
-- url     : https://prove2.me/submissions/57e80e35-8c49-4473-bcd3-2c21eef25602

import Definitions.hex_8f.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_DecompW
import Definitions.hex_45.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDone
import Definitions.hex_70.hex_dc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_GIdilFull
import Theorems.hex_fa.hex_5f.Thm_P2M_PositivityTheory_SiegelWeilFormula_Kdil_gIdil__fed962dcec04
import Theorems.hex_27.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_KFock_isSw_fP
import Theorems.hex_b8.hex_10.Thm_PositivityTheory_SiegelWeilFormula_Kdil_locFamG_done


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution (hT : TAll) (hAux : AuxiliaryPrimeFunction) (hLE : LocOpEx) (hAw : AwayAct) (hLI : LocInst) : GIdil :=
  gIdil' hT hAux hLE hAw (locFamG_done hT hAux (fun _ _ P => KFock.isSw_fP P) hLI)
end PositivityTheory.SiegelWeilFormula.Kdil
