-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.periodic_slash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:46:30.129132+00:00
-- url     : https://prove2.me/submissions/dc85848c-98cb-46d6-a0c6-ba8abd99d0b7

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (f : ModularForm Γ k) (σ γ : SL(2, ℤ)) (n : ℤ)
    (hγ : γ ∈ Γ) (h : γ * σ = σ * ModularGroup.T ^ n) :
    Function.Periodic (((f : ℍ → ℂ) ∣[k] σ) ∘ ofComplex) ((n : ℝ) : ℂ) := by
  have h1 : (f : ℍ → ℂ) ∣[k] γ = f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  have h2 : ((f : ℍ → ℂ) ∣[k] σ) ∣[k] (ModularGroup.T ^ n) = (f : ℍ → ℂ) ∣[k] σ := by
    rw [← SlashAction.slash_mul, ← h, SlashAction.slash_mul, h1]
  have h3 : ∀ z : ℍ, ((f : ℍ → ℂ) ∣[k] σ) ((n : ℝ) +ᵥ z) = ((f : ℍ → ℂ) ∣[k] σ) z := by
    intro z
    have := (ModularForm.slash_action_eq'_iff k _ (ModularGroup.T ^ n) z).mp (congrFun h2 z)
    rw [modular_T_zpow_smul, ModularGroup.coe_T_zpow] at this
    simpa using this
  intro w
  by_cases! hw : 0 < w.im
  · have : 0 < (w + (n : ℝ)).im := by simp [hw]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos this, ofComplex_apply_of_im_pos hw]
    rw [← h3 ⟨w, hw⟩]
    refine congrArg _ (UpperHalfPlane.ext ?_)
    simp [add_comm]
  · have : (w + (n : ℝ)).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos this, ofComplex_apply_of_im_nonpos hw]
end GlobalTheory.HeckeFamilyMatrices.Par
