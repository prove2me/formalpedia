-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.PerCoc.slash_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:39.628104+00:00
-- url     : https://prove2.me/submissions/b75784f0-1ce1-4ecb-85ba-23467e007ef8

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc
namespace GlobalTheory.HeckeFamilyMatrices.PerCoc
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (f : ModularForm Γ k) (γ : Γ) :
    (⇑f) ∣[k] (γ : SL(2, ℤ)) = ⇑f := by
  rw [ModularForm.SL_slash]
  exact f.slash_action_eq' _ ⟨γ, γ.2, rfl⟩
end GlobalTheory.HeckeFamilyMatrices.PerCoc
