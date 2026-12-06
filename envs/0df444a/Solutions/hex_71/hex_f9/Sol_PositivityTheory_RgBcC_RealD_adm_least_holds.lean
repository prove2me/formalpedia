-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.adm_least_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:06.264338+00:00
-- url     : https://prove2.me/submissions/7b63d5ba-a9e9-4a37-a48b-44740dcff5c2

import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Definitions.hex_43.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalMemUnitary
import Definitions.hex_45.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Definitions.hex_9a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_N2TopReal
import Definitions.hex_c2.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracInequalityKTypes
import Theorems.hex_dc.hex_50.Thm_PositivityTheory_RgBcC_RealD_adm_least_zero_holds
import Theorems.hex_12.hex_2a.Thm_PositivityTheory_RgBcC_RealD_adm_least_of_zero_module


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
theorem _root_.solution : AdmLeast := adm_least_of_zero_module adm_least_zero_holds
end PositivityTheory.RgBcC.RealD
