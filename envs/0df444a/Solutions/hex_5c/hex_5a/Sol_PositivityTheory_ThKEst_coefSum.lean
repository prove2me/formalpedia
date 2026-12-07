-- Prove2me | solution 1 for PositivityTheory.ThKEst.coefSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:30.360016+00:00
-- url     : https://prove2.me/submissions/13ebbab6-5fcf-4d88-96b4-533c27c22e3c

import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_5e.hex_5e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSum
import Theorems.hex_26.hex_a5.Thm_PositivityTheory_ThKEst_annih
import Theorems.hex_83.hex_f3.Thm_PositivityTheory_ThKEst_coefSum_of_annih


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution : CoefSum := coefSum_of_annih annih
end PositivityTheory.ThKEst
