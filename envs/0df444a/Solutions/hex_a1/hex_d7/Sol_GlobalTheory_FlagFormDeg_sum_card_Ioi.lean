-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.sum_card_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:04:40.109133+00:00
-- url     : https://prove2.me/submissions/9e7d6d10-3dbf-45f2-afaa-ba331069b7fb

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (N : ℕ) : ∑ a : Fin N, (Finset.Ioi a).card = N * (N - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [← Finset.sum_range_id, Fin.sum_univ_eq_sum_range (fun i => N - 1 - i), Finset.sum_range_reflect (fun i => i)]
end GlobalTheory.FlagFormDeg
