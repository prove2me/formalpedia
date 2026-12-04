-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.continuous_lowRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:16:54.10294+00:00
-- url     : https://prove2.me/submissions/b412c00e-961b-42f0-96c1-8c7121be25c1

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_ea.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitTailEstimates
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand
import Theorems.hex_e4.hex_53.Thm_Formalism_FourierDecayAlt_P_G7_continuous_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.G MeasureTheory Filter
noncomputable section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (n : ℕ) : Continuous (fun a : Fin n → ℂ => lowRow a) := by
  unfold lowRow
  exact P.G7.continuous_blk continuous_const continuous_const continuous_id continuous_const
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
