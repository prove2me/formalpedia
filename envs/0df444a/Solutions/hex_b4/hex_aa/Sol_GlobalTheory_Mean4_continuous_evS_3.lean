-- Prove2me | solution 3 for GlobalTheory.Mean4.continuous_evS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:57.272485+00:00
-- url     : https://prove2.me/submissions/6436bb8a-a4df-4a0d-a89a-4975e65a1f3f

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4
variable {D : D7} {Y : ShimX D.what₂.Tau}
theorem solution (P : MvPolynomial (Option (D.what₂.Tau × Fin Y.N)) ℝ) :
    Continuous fun u : Wt Y => evS Y P u 0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold evS; first | fun_prop | continuity | measurability | simp_all | aesop)
