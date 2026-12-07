-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:04:53.899316+00:00
-- url     : https://prove2.me/submissions/e78f9404-346c-437b-8a48-fdb673534b91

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
theorem solution (κ : ℝ) (n : ℕ) (t : ℂ) (P : C.LPt) : D.bSt κ ((n, t) :: P) = betaZ κ n * D.bSt κ P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
