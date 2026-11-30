-- Prove2me | solution 1 for GlobalTheory.Mean4.NearWall.sup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:56:08.001165+00:00
-- url     : https://prove2.me/submissions/8fa8fa7c-47cc-4e14-8a27-dc07a775624f

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees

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
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)
namespace GlobalTheory.Mean4.NearWall
theorem _root_.solution (u : Wt Y) (c : ℝ) (hc : 0 ≤ c) (h : ∀ τ i, |u τ i| ≤ c) : supAbs Y u ≤ c :=
  Real.iSup_le (fun x => h x.1 x.2) hc
end GlobalTheory.Mean4.NearWall
