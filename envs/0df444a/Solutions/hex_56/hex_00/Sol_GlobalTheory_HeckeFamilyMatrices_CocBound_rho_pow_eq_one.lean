-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.rho_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:14.876501+00:00
-- url     : https://prove2.me/submissions/9cf31316-f23c-4504-88a4-5df5faab199a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_one
import Theorems.hex_b3.hex_06.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_pow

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
theorem _root_.solution (w : ℕ) (g : SL(2, ℤ)) (m : ℕ) (h : g ^ m = 1) : rho w g ^ m = 1 := by
  rw [rho_pow, h]; ext1 v; exact rho_one w v
end GlobalTheory.HeckeFamilyMatrices.CocBound
