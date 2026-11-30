-- Prove2me | solution 1 for GlobalTheory.T.shape_final_of_shape_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:27:46.837506+00:00
-- url     : https://prove2.me/submissions/80f0dcf6-5929-48de-8ffe-0e7a5f8bd488

import Mathlib
import Definitions.hex_e1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChange
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_06.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChangeStatement
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_Mean4_shapeF_of_shapeC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ShapeC Φ hh → ShapeF Φ hh := by
  first | exact @GlobalTheory.Mean4.shapeF_of_shapeC | exact GlobalTheory.Mean4.shapeF_of_shapeC | (intros; apply GlobalTheory.Mean4.shapeF_of_shapeC <;> assumption)
end _root_.GlobalTheory.T
