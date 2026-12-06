-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.spectral_word_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:55.002469+00:00
-- url     : https://prove2.me/submissions/3b2b0f1f-e4a4-4224-9db3-a46001231291

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Theorems.hex_d9.hex_65.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_nfp_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : JSWordNF := by
  intro k r z z' Wp Wq _ _ _ _ _ _ π π' X l s Wv hW js
  obtain ⟨K, m, ab, hm, hab, hE⟩ := JSW.nfp_all X l s Wv hW js
  exact ⟨K, m, ab, fun i => (hm i).continuousOn, hab, hE⟩
end Formalism.FourierDecayAlt.P.CutSE
