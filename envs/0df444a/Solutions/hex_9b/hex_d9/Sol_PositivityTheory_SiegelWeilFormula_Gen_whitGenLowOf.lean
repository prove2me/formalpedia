-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.whitGenLowOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:56.109591+00:00
-- url     : https://prove2.me/submissions/b153dce2-4f29-4f39-8408-ccad14fb5aa4

import Definitions.hex_13.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_AnalyticAtUpdateZero
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_43.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsSdWSdHerm
import Definitions.hex_87.hex_91.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_HasCoordOfFiniteDimensional
import Definitions.hex_de.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_WhitGenLowOf
import Theorems.hex_69.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_Gen_WL_whitGenLowOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Gen
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gen.WhitGenLowOf := PositivityTheory.SiegelWeilFormula.Gen.WL.whitGenLowOf
end PositivityTheory.SiegelWeilFormula.Gen
