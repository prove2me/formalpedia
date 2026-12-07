-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:03:38.507143+00:00
-- url     : https://prove2.me/submissions/bcc6992e-dc01-4d50-b0d3-d3a81906513d

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section
variable {r : ℕ} {TT : ℝ}
theorem solution : smSubM r TT ⊤ = MA.smSub r TT := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
