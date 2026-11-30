-- Prove2me | solution 1 for GlobalTheory.LthPowRed.val_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:50.507333+00:00
-- url     : https://prove2.me/submissions/7be1a3d1-7584-41ff-8a63-92fd3c790ef2

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes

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
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ∈ A ∧ x ∉ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, ← ValuationSubring.valuation_le_one_iff]
  constructor
  · intro h; rw [h]; exact ⟨le_rfl, lt_irrefl _⟩
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 (not_lt.1 h2)
end GlobalTheory.LthPowRed
