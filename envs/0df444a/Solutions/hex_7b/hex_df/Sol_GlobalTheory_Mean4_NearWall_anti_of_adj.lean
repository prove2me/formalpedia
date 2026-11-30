-- Prove2me | solution 1 for GlobalTheory.Mean4.NearWall.anti_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:15.584039+00:00
-- url     : https://prove2.me/submissions/b780810c-beaf-45a8-86b4-97505da6645f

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
namespace GlobalTheory.Mean4.NearWall
theorem _root_.solution {N : ℕ} (v : Fin N → ℝ) (h : ∀ a b : Fin N, (b : ℕ) = a + 1 → v b ≤ v a) (a b : Fin N)
    (hab : a ≤ b) : v b ≤ v a := by
  obtain ⟨b, hb⟩ := b
  have hab' : (a : ℕ) ≤ b := hab
  induction b, hab' using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hn' : n < N := by omega
    exact (h ⟨n, hn'⟩ ⟨n + 1, hb⟩ rfl).trans (ih hn' hn)
end GlobalTheory.Mean4.NearWall
