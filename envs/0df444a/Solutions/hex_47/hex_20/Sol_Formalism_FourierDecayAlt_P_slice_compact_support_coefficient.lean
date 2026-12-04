-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.slice_compact_support_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:21:56.572767+00:00
-- url     : https://prove2.me/submissions/fc36d138-b855-489f-b475-bbef3c1f1d32

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Theorems.hex_6a.hex_8d.Thm_Formalism_FourierDecayAlt_P_PBE_slice_pos_cpt
import Theorems.hex_1e.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBE_slice_level_zero_compact_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.SliceCpt := by
  intro Wp Wq _ _ _ _ _ _ P p F j hj w a ha hF e
  unfold Formalism.FourierDecayAlt.KB.slv
  rcases Nat.eq_zero_or_pos j with h0 | h1
  · subst h0
    exact Formalism.FourierDecayAlt.P.PBE.slice_level_zero_compact_support P.k P.r Wp Wq p.T F hF hj w a _ ha e
  · exact Formalism.FourierDecayAlt.P.PBE.slice_pos_cpt P.k P.r Wp Wq p.T F hF j hj h1 w a _ ha e
end Formalism.FourierDecayAlt.P
