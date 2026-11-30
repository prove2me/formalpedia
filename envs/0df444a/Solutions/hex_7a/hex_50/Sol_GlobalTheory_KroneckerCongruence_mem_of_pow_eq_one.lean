-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.mem_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:45.274503+00:00
-- url     : https://prove2.me/submissions/db94c5af-e5a0-459b-9ffc-63ec37501776

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution {w : Ω} {n : ℕ} (hn : n ≠ 0) (hw : w ^ n = 1) : w ∈ V := by
  rw [← ValuationSubring.valuation_le_one_iff]
  by_contra h
  push_neg at h
  have := one_lt_pow₀ h hn
  rw [← map_pow, hw, map_one] at this
  exact lt_irrefl _ this
end GlobalTheory.KroneckerCongruence
