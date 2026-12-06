-- Prove2me | solution 1 for GlobalTheory.DoublingEv.evDbl_boxFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:22:17.033162+00:00
-- url     : https://prove2.me/submissions/5f03125b-6f28-489b-990b-943e90c5fc81

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoublingEv
variable {R : Type}

theorem solution {κ κ₁ : Type} (e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)) (φ₁ φ₂ : (κ → R) → ℂ) :
    evDbl e (boxFun φ₁ φ₂) = boxFun (e φ₁) (conjMap e φ₂) := by
  funext s
  change e (fun x₁ => conjMap e (fun x₂ => boxFun φ₁ φ₂ (Sum.elim x₁ x₂)) (s ∘ Sum.inr)) (s ∘ Sum.inl) =
    boxFun (e φ₁) (conjMap e φ₂) s
  have h1 : ∀ x₁, conjMap e (fun x₂ => boxFun φ₁ φ₂ (Sum.elim x₁ x₂)) (s ∘ Sum.inr) =
      φ₁ x₁ * conjMap e φ₂ (s ∘ Sum.inr) := by
    intro x₁
    have hfn : (fun x₂ => boxFun φ₁ φ₂ (Sum.elim x₁ x₂)) = φ₁ x₁ • φ₂ := by
      funext x₂; simp [boxFun, Pi.smul_apply, smul_eq_mul]
    rw [hfn, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h1]
  have h2 : (fun x₁ => φ₁ x₁ * conjMap e φ₂ (s ∘ Sum.inr)) = conjMap e φ₂ (s ∘ Sum.inr) • φ₁ := by
    funext x₁; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl
