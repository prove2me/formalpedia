-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.zMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:10.819288+00:00
-- url     : https://prove2.me/submissions/b670413c-198f-4029-a99b-8155cbb8c0d0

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
namespace GlobalTheory.HeckeFamilyMatrices.CocBound
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (w : ℕ) : Function.Injective (zMap Γ w) := by
  intro z z' h
  apply Subtype.ext
  funext γ
  exact congrArg (fun f : cocyc Γ (rho w) => (f.1 γ : ℂ[X])) h
end GlobalTheory.HeckeFamilyMatrices.CocBound
