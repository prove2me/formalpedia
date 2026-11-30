-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:38:56.725839+00:00
-- url     : https://prove2.me/submissions/79f39620-4dd2-4943-8b68-ce600ba3373e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_06.hex_e2.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_slP
import Theorems.hex_d1.hex_d5.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_one_zero
import Theorems.hex_63.hex_3c.Thm_GlobalTheory_HeckeFamilyMatrices_Par_coeff_eichler
import Theorems.hex_e8.hex_ff.Thm_GlobalTheory_HeckeFamilyMatrices_Par_coeff_eichler_period
import Theorems.hex_9f.hex_9c.Thm_GlobalTheory_HeckeFamilyMatrices_Par_periodic_slash
import Theorems.hex_3a.hex_78.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lambda_slParabolic
import Theorems.hex_38.hex_63.Thm_GlobalTheory_EichlerChange_coeff_eichler
import Theorems.hex_fd.hex_f1.Thm_GlobalTheory_T_eichlerIntegralFromI_slash_change_of_variables
import Theorems.hex_a0.hex_ff.Thm_GlobalTheory_T_eichlerPeriodCocycle_mem_cocycles_and_eq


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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℕ} (hk : 2 ≤ k) (f : ModularForm Γ (k : ℤ))
    (σ : SL(2, ℤ)) (γ : Γ) (n : ℕ) (hn : 0 < n) (h : γ * σ = σ * ModularGroup.T ^ (n : ℤ)) :
    lam (k - 2) (mat σ 0 0 : ℤ) (mat σ 1 0 : ℤ) (per Γ (k - 2) f γ) =
      n * valueAtInfty ((f : ℍ → ℂ) ∣[(k : ℤ)] σ) := by
  obtain ⟨c, hc⟩ := GlobalTheory.T.eichlerIntegralFromI_slash_change_of_variables k hk f f.holo' σ
  have key : ∀ τ : ℍ, lam (k - 2) (mat σ 0 0 : ℤ) (mat σ 1 0 : ℤ) (eichler (k - 2) f (σ • τ)) =
      (eichler (k - 2) ((f : ℍ → ℂ) ∣[(k : ℤ)] σ) τ).coeff (k - 2) + c.coeff (k - 2) := by
    intro τ
    rw [← coeff_add, ← hc τ, ← lam_one_zero, lam_slP]
    simp
  rw [(GlobalTheory.T.eichlerPeriodCocycle_mem_cocycles_and_eq Γ k hk f).2 γ (σ • UpperHalfPlane.I), map_sub, lambda_slParabolic _ σ γ n h, ← mul_smul, h,
    mul_smul, key, key, modular_T_zpow_smul, coeff_eichler_period _ n hn, coeff_eichler]
  · simp
  · simpa using periodic_slash f σ γ n γ.2 h
  · rw [ModularForm.SL_slash]
    exact MDifferentiable.slash f.holo' _ _
  · exact ModularFormClass.bdd_at_infty_slash f σ
end GlobalTheory.HeckeFamilyMatrices.Par
