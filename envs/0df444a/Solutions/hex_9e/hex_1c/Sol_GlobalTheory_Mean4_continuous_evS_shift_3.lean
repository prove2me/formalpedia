-- Prove2me | solution 3 for GlobalTheory.Mean4.continuous_evS_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:22:39.245713+00:00
-- url     : https://prove2.me/submissions/33577d74-2b85-4da7-81ee-0ed0208f0073

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_49.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
theorem solution {D : D7} {Y : ShimX D.what₂.Tau} (A : SlopeTestRemainingChoices Y)
    (P : MvPolynomial (Option (D.what₂.Tau × Fin Y.N)) ℝ) (u : Wt Y) :
    Continuous (fun s : ℝ => evS Y P (A.sh u s) s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold evS; try unfold A.sh; first | fun_prop | continuity | measurability | simp_all | aesop)
