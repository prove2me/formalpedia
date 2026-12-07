-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:11.094332+00:00
-- url     : https://prove2.me/submissions/81aed815-df56-4b79-a9c0-fd9af1983492

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
theorem solution (κ : ℝ) : D.bSt κ [] = 1 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
