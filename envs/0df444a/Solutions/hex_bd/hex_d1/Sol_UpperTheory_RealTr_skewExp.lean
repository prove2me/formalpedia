-- Prove2me | solution 1 for UpperTheory.RealTr.skewExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:38.844812+00:00
-- url     : https://prove2.me/submissions/c3665402-3aff-487c-8e03-f2c00692f04d

import Mathlib
import Definitions.hex_0d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RealTrOfAll
import Definitions.hex_fe.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryExistsSkewLog
import Definitions.hex_95.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SkewExp
import Theorems.hex_ee.hex_38.Thm_GlobalTheory_unitary_exists_skew_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ComplexConjugate ContDiff
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ n : ℕ, (∀ X : Mat n, Xᴴ = -X → NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ k : UK n, ∃ X : Mat n, Xᴴ = -X ∧ NormedSpace.exp X = k.1 := by
  intro n
  refine ⟨fun X hX => ?_, fun k => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
    rw [← Matrix.exp_conjTranspose, hX,
      ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  · obtain ⟨X, p, hX, hk, -⟩ := GlobalTheory.unitary_exists_skew_log n k.1 (Matrix.mem_unitaryGroup_iff'.mp k.2)
    exact ⟨X, hX, hk⟩
end UpperTheory.RealTr
