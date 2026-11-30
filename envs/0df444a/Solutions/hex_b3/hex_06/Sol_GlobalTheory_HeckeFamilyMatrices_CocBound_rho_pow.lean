-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.rho_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:18.915412+00:00
-- url     : https://prove2.me/submissions/3f60bf9b-0142-4a3c-a768-4359a9dfc66a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_mul
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_one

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
theorem _root_.solution (w : ℕ) (g : SL(2, ℤ)) (m : ℕ) : rho w g ^ m = rho w (g ^ m) := by
  induction m with
  | zero => ext1 v; simp [rho_one]
  | succ m ih => ext1 v; rw [pow_succ', pow_succ, rho_mul, ← ih]; rfl
end GlobalTheory.HeckeFamilyMatrices.CocBound
