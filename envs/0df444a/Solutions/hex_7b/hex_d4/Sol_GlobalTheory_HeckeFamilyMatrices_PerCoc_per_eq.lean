-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.PerCoc.per_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:14.84113+00:00
-- url     : https://prove2.me/submissions/89ec6436-2bea-4cf7-a067-e8869c4fa465

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_eichler_I
import Theorems.hex_b2.hex_fb.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_slash_eq_self
import Theorems.hex_fd.hex_f1.Thm_GlobalTheory_T_eichlerIntegralFromI_slash_change_of_variables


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
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (k : ℕ) (hk : 2 ≤ k) (f : ModularForm Γ (k : ℤ)) (γ : Γ) (τ : ℍ) :
    per Γ (k - 2) ⇑f γ =
      slP (k - 2) (mat γ) (eichler (k - 2) ⇑f ((γ : SL(2, ℤ)) • τ)) - eichler (k - 2) ⇑f τ := by
  obtain ⟨c, hc⟩ := GlobalTheory.T.eichlerIntegralFromI_slash_change_of_variables k hk ⇑f f.holo' γ
  rw [slash_eq_self] at hc
  rw [per, hc, hc, eichler_I]
  ring
end GlobalTheory.HeckeFamilyMatrices.PerCoc
