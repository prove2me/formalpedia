-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HeckeEqv.hecke_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:13.158256+00:00
-- url     : https://prove2.me/submissions/0de6d9c8-2019-4426-8a35-2158a8c5c757

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlashStatement
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMulStatement
import Definitions.hex_5f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSumStatement
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosetsStatement
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
import Definitions.hex_60.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevelStatement
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Theorems.hex_29.hex_91.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_toGL_mul
import Theorems.hex_37.hex_54.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_toGL_smul_mat
import Theorems.hex_a1.hex_45.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_eichler_mem
import Theorems.hex_99.hex_59.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_polySlash_mem
import Theorems.hex_0b.hex_c8.Thm_GlobalTheory_T_eichlerIntegralFromI_finset_sum
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_T_eichlerIntegral_changeOfVariables_intMatrix_slash
import Theorems.hex_a0.hex_ff.Thm_GlobalTheory_T_eichlerPeriodCocycle_mem_cocycles_and_eq
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_T_polyDegreeSlashAction_matrix_mul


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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HeckeEqv
namespace GlobalTheory.HeckeFamilyMatrices.HeckeEqv
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (k : ℕ) (hk2 : 2 ≤ k) (f : ModularForm Γ (k : ℤ))
    {ι : Type} [Fintype ι] (δ : ι → Matrix (Fin 2) (Fin 2) ℤ) (hδ : ∀ i, 0 < (δ i).det)
    (hπ : ∀ γ : Γ, ∃ π : Equiv.Perm ι, ∀ i, ∃ γ' : Γ, δ i * mat γ = mat γ' * δ (π i)) :
    per Γ (k - 2) (hkF (k : ℤ) δ ⇑f) - hk Γ (k - 2) δ (per Γ (k - 2) ⇑f) ∈ B1 Γ (k - 2) := by
  have hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ⇑f := f.holo'
  have hdet : ∀ i, (δ i).det ≠ 0 := fun i => (hδ i).ne'
  have hpc := (GlobalTheory.T.eichlerPeriodCocycle_mem_cocycles_and_eq Γ k hk2 f).2
  set w := k - 2 with hw
  set F := eichler w ⇑f with hF
  set c : ι → ℂ[X] := fun i => slP w (δ i) (F (toGL (δ i) • UpperHalfPlane.I)) with hc
  set C := ∑ i, c i with hCdef
  have hC : -C ∈ degreeLT ℂ (w + 1) :=
    Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => polySlash_mem _ _ _)
  refine ⟨⟨-C, hC⟩, ?_⟩
  funext γ
  have hγdet : (mat (γ : SL(2, ℤ))).det ≠ 0 := by simp [mat]
  obtain ⟨hex⟩ : Nonempty (∃ π : Equiv.Perm ι, ∀ i, ∃ γ' : Γ, δ i * mat γ = mat γ' * δ (π i)) := ⟨hπ γ⟩
  have e2 : hk Γ w δ (per Γ w ⇑f) γ =
      ∑ i, slP w (δ (hex.choose i)) (per Γ w ⇑f (hex.choose_spec i).choose) := by
    simp only [hk, LinearMap.pi_apply, dif_pos hex, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
  have e1 : per Γ w (hkF (k : ℤ) δ ⇑f) γ =
      ∑ i, (slP w (δ i * mat γ) (F (toGL (δ i * mat γ) • UpperHalfPlane.I)) - slP w (mat γ) (c i)) := by
    simp only [per, hkF]
    rw [GlobalTheory.T.eichlerIntegralFromI_finset_sum w _ (fun i => hfd.slash _ _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := GlobalTheory.T.eichlerIntegral_changeOfVariables_intMatrix_slash k hk2 ⇑f hfd (δ i) (hδ i) ((γ : SL(2, ℤ)) • UpperHalfPlane.I)
    rw [eq_sub_of_add_eq h.symm, map_sub, GlobalTheory.T.polyDegreeSlashAction_matrix_mul w (δ i) (mat γ) _ (eichler_mem _ _ _),
      toGL_mul _ _ (hdet i) hγdet, mul_smul, toGL_smul_mat]
  have e3 : ∀ i, slP w (δ i * mat γ) (F (toGL (δ i * mat γ) • UpperHalfPlane.I)) =
      slP w (δ (hex.choose i)) (per Γ w ⇑f (hex.choose_spec i).choose) + c (hex.choose i) := by
    intro i
    set γ' := (hex.choose_spec i).choose
    have hγ' : δ i * mat γ = mat γ' * δ (hex.choose i) := (hex.choose_spec i).choose_spec
    have hγ'det : (mat (γ' : SL(2, ℤ))).det ≠ 0 := by simp [mat]
    rw [hγ', toGL_mul _ _ hγ'det (hdet _), mul_smul, toGL_smul_mat,
      GlobalTheory.T.polyDegreeSlashAction_matrix_mul w (mat γ') (δ (hex.choose i)) _ (eichler_mem _ _ _),
      hpc γ' (toGL (δ (hex.choose i)) • UpperHalfPlane.I), map_sub]
    simp only [hc]
    abel
  have hsum : ∑ i, c (hex.choose i) = C := Equiv.sum_comp hex.choose c
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Pi.sub_apply]
  rw [e1, e2]
  simp only [e3, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, ← map_sum, map_neg]
  abel
end GlobalTheory.HeckeFamilyMatrices.HeckeEqv
