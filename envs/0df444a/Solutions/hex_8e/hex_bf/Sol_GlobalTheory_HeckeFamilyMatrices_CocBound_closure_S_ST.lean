-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.closure_S_ST
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:09.577763+00:00
-- url     : https://prove2.me/submissions/3b0c1cd7-2f00-4c8c-8b22-acaca447ace8

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial
open scoped MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
open ModularGroup
namespace GlobalTheory.HeckeFamilyMatrices.CocBound
theorem _root_.solution : Subgroup.closure ({S, S * T} : Set SL(2, ℤ)) = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hS : S ∈ Subgroup.closure ({S, S * T} : Set SL(2, ℤ)) := Subgroup.subset_closure (by simp)
  have hU : S * T ∈ Subgroup.closure ({S, S * T} : Set SL(2, ℤ)) := Subgroup.subset_closure (by simp)
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hS) hU
    simpa using this
end GlobalTheory.HeckeFamilyMatrices.CocBound
