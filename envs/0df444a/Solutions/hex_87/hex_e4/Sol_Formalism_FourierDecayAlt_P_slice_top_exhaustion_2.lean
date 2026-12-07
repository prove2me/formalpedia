-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.slice_top_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:53.773425+00:00
-- url     : https://prove2.me/submissions/9c48e105-cb30-4ec0-9059-7155024c5d41

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_66.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Side0PosOf
import Definitions.hex_6f.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceTopZero
import Definitions.hex_b9.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXSliceTop
import Theorems.hex_84.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutEXSlice_sliceTop_pos
import Theorems.hex_86.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutEXSl0_sliceTop_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutEX.SliceTop := by
  intro Wp Wq _ _ _ _ _ _ P p G hG h hh γ hγ hGG
  rcases Nat.eq_zero_or_pos P.r with h0 | h1
  · exact CutEXSl0.sliceTop_zero Wp Wq P p h0 G hG h hh γ hγ hGG
  · exact CutEXSlice.sliceTop_pos Wp Wq P p h1 G hG h hh γ hγ hGG
end Formalism.FourierDecayAlt.P
