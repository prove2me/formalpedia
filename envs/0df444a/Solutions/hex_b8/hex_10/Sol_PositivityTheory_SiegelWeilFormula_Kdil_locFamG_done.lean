-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.locFamG_done
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:56:57.533101+00:00
-- url     : https://prove2.me/submissions/ba3f9f26-9001-42f5-8a6a-9f9b7cd4b3db

import Definitions.hex_f8.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocTop
import Definitions.hex_fe.hex_64.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_GoodAwayEx
import Definitions.hex_45.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDone
import Theorems.hex_ed.hex_ad.Thm_P2M_PositivityTheory_SiegelWeilFormula_Kdil_locFamG_of__e8fb51d189cb
import Theorems.hex_db.hex_57.Thm_PositivityTheory_SiegelWeilFormula_KFock_goodAwayEx
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
theorem _root_.solution (hT : TAll) (hA : AuxiliaryPrimeFunction) (hFP : FPSw) (hLI : LocInst) : LocFamG :=
  locFamG_of' hT hA PositivityTheory.SiegelWeilFormula.KFock.goodAwayEx hFP hLI
end PositivityTheory.SiegelWeilFormula.Kdil
