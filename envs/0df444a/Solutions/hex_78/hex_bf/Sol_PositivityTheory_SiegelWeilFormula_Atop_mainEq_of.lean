-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Atop.mainEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:15:31.323673+00:00
-- url     : https://prove2.me/submissions/67e184a5-7708-4f82-816b-a9284cc71e2d

import Definitions.hex_72.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSchwartzSums_HolValueAtFinsum
import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_1e.hex_b9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_MainEq
import Theorems.hex_fd.hex_ec.Thm_PositivityTheory_SiegelWeilFormula_Atop_mainC_of
import Theorems.hex_c6.hex_b3.Thm_PositivityTheory_SiegelWeilFormula_Atop_eisAll_of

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
open PositivityTheory PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula
namespace Atop
theorem _root_.solution : MainEqOf := by
  intro hA hT hTC hRD hAux hFM hLE hLo hLI hGS hGI hGD hKP hPK hSK hLB hLS hU hEW hWE F E _ _ _ _ _ σ d hmn
  exact Atop.mainC_of 2 hA hT hTC hRD hAux hFM hLE hLo hLI hGS hGI hGD hKP hPK hSK hLB hLS hU d hmn.ge
    (Atop.eisAll_of hSK hEW d) (fun Φ hΦ => hWE F E σ d hmn Φ hΦ)
end Atop
end PositivityTheory.SiegelWeilFormula
