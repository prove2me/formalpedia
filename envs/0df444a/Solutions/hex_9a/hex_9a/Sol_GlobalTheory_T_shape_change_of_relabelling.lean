-- Prove2me | solution 1 for GlobalTheory.T.shape_change_of_relabelling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:10.082709+00:00
-- url     : https://prove2.me/submissions/263e3ef6-e0ee-4aae-b7fe-2fd73f2b2108

import Mathlib
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_f6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabellingStatement
import Theorems.hex_f4.hex_b9.Thm_GlobalTheory_Mean4_EqualCoeff_shapeC_of_shapeT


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
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), 0 < Y.vol → Relabel Φ → FlagHt D.what₂.Tau Y.N hh → ShapeT Φ hh → ShapeC Φ hh := by
  first | exact @GlobalTheory.Mean4.EqualCoeff.shapeC_of_shapeT | exact GlobalTheory.Mean4.EqualCoeff.shapeC_of_shapeT | (intros; apply GlobalTheory.Mean4.EqualCoeff.shapeC_of_shapeT <;> assumption)
end _root_.GlobalTheory.T
