-- Prove2me | solution 1 for GlobalTheory.T.equal_volume_and_slope_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:35.705652+00:00
-- url     : https://prove2.me/submissions/143fc26f-0a52-4821-a6cd-d0e845721d5e

import Mathlib
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMean
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMeanStatement
import Theorems.hex_85.hex_d5.Thm_GlobalTheory_Mean4_volEq_and_slopeMean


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
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (Φ : ℝ → Fn Y) (C : ℝ), 2 < D.R.f * (Y.N - 1) → LimFam Φ → PolySize A Φ → Agree A → Degrees A → EqVol A → Propor Y → Lower Φ C → GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.VolEq Y ∧ GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.SlopeMean Y C := by
  first | exact @GlobalTheory.Mean4.volEq_and_slopeMean | exact GlobalTheory.Mean4.volEq_and_slopeMean | (intros; apply GlobalTheory.Mean4.volEq_and_slopeMean <;> assumption)
end _root_.GlobalTheory.T
