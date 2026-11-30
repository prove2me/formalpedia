-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.adjoint_leibniz_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:05:12.205082+00:00
-- url     : https://prove2.me/submissions/fbd971e7-a558-4ce3-aa41-8ca1b0f46ab8

import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Theorems.hex_0f.hex_72.Thm_Formalism_FourierDecayAlt_P_JFxI_adjOp_order
import Theorems.hex_59.hex_2d.Thm_Formalism_FourierDecayAlt_P_JFxI_adjOp_apply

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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.JFxI.AdjLeibniz := by
  intro k r Wp Wq _ _ _ _ _ _ D Θ hS
  exact ⟨JFxI.adjOp Θ, JFxI.adjOp_order Θ, fun f hf g hg => JFxI.adjOp_apply D Θ hS f hf g hg⟩
end Formalism.FourierDecayAlt.P
