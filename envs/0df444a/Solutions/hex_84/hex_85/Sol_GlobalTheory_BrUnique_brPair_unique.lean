-- Prove2me | solution 1 for GlobalTheory.BrUnique.brPair_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:07.137288+00:00
-- url     : https://prove2.me/submissions/f44055a7-ca8a-418d-bc78-6634b973f6f9

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_42.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantGLOfEquivariantUnitaryCoefficientSpacStatement
import Definitions.hex_0b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariantStatement
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEquivEqSmul
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds
import Theorems.hex_3d.hex_fe.Thm_GlobalTheory_BrRat_covOf_eq
import Theorems.hex_29.hex_03.Thm_GlobalTheory_BrUnique_invTrK_invTrK
import Theorems.hex_8e.hex_f4.Thm_GlobalTheory_BrUnique_pairBK_rhoK
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_BrUnique_unitaryEquiv_eq_smul
import Theorems.hex_d2.hex_fa.Thm_GlobalTheory_FunObj_funEquiv_rhoK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory GlobalTheory.BrUnique
variable {ι : Type} [Fintype ι] {N n : ℕ}
theorem solution (hN : N = n + 1) (hn : 1 ≤ n) {Λ : ι → DomWeight N} {σ : ι → DomWeight n}
    (hI : ∀ τ, Br.Interlace hN (Λ τ) (σ τ)) (hS : ∀ τ, Br.SameShift (Λ τ) (σ τ))
    (B : VV ℂ Λ →ₗ[ℂ] (VV ℂ fun τ => (σ τ).dual) →ₗ[ℂ] ℂ)
    (hB : ∀ (u : ι → Matrix.unitaryGroup (Fin n) ℂ) (v : VV ℂ Λ) (f : VV ℂ fun τ => (σ τ).dual),
      B (rhoK Λ (diagU hN u) v) (rhoK (fun τ => (σ τ).dual) (uGL u) f) = B v f) :
    ∃ c : ℂ, B = c • GlobalTheory.FunObj.brPair σ hN Λ := by
  haveI : FiniteDimensional ℂ (VV ℂ σ) := Module.Finite.of_basis (bVV ℂ σ)
  have hnd := pairingBNondegenerate_holds ℂ ι n σ
  let φ : VV ℂ Λ →ₗ[ℂ] VV ℂ σ :=
    (LinearMap.BilinForm.toDual (pairBK σ) hnd).symm.toLinearMap ∘ₗ B.compl₂ (GlobalTheory.FunObj.funEquiv σ).toLinearMap
  have hp : ∀ v y, pairBK σ (φ v) y = B v (GlobalTheory.FunObj.funEquiv σ y) := fun v y => by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.BilinForm.apply_toDual_symm_apply,
      LinearMap.compl₂_apply]
  have hinv : ∀ (u : ι → Matrix.unitaryGroup (Fin n) ℂ) v F,
      B (rhoK Λ (diagU hN u) v) F = B v (rhoK (fun τ => (σ τ).dual) (uGL u)⁻¹ F) := fun u v F => by
    have h := hB u v (rhoK (fun τ => (σ τ).dual) (uGL u)⁻¹ F)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  have hφ : ∀ (u : ι → Matrix.unitaryGroup (Fin n) ℂ) (v : VV ℂ Λ),
      φ (rhoK Λ (diagU hN u) v) = rhoK σ (uGL u) (φ v) := fun u v => by
    refine sub_eq_zero.1 (hnd.1 _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hp, hinv]
    obtain ⟨y', rfl⟩ : ∃ y', y = rhoK σ (invTrK (uGL u)) y' :=
      ⟨rhoK σ (invTrK (uGL u))⁻¹ y, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]⟩
    rw [pairBK_rhoK, hp, GlobalTheory.FunObj.funEquiv_rhoK, ← Module.End.mul_apply, ← map_mul, invTrK_invTrK, inv_mul_cancel,
      map_one, Module.End.one_apply]
  obtain ⟨c, hc⟩ := unitaryEquiv_eq_smul hN hn hI hS φ hφ
  refine ⟨c, LinearMap.ext₂ fun v f => ?_⟩
  have e : f = GlobalTheory.FunObj.funEquiv σ (GlobalTheory.FunObj.covOf σ f) := by rw [GlobalTheory.BrRat.covOf_eq, LinearEquiv.apply_symm_apply]
  rw [e, ← hp, hc, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    ← e]
  simp only [GlobalTheory.FunObj.brPair, LinearMap.compl₁₂_apply]
