-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:07.160052+00:00
-- url     : https://prove2.me/submissions/6efe02c7-bb05-483c-886a-ac17f31ca620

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold smSubM; try unfold MA.smSub; first | rfl | simp_all | ring | omega | grind | aesop)
