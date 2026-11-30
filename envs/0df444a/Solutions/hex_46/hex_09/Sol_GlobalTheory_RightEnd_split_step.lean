-- Prove2me | solution 1 for GlobalTheory.RightEnd.split_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:15.579662+00:00
-- url     : https://prove2.me/submissions/40e1211f-8173-4769-9060-e62d6a29c374

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_41.hex_72.Thm_GlobalTheory_RightEnd_map_aeval
import Theorems.hex_a1.hex_17.Thm_GlobalTheory_RightEnd_aeval_eigen
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution {ρ : Representation ℂ G V} {σ : Representation ℂ G Y} (B A : Subrepresentation ρ)
    (φ : (subQuot B A).Equiv σ) (z : G) (hz : ∀ g, g * z = z * g) (c : ℂ) (hσ : ∀ y, σ z y = c • y)
    (q₁ q₂ : ℂ[X]) (h₁ : q₁.eval c ≠ 0) (h₂ : q₂.eval c ≠ 0)
    (k₁ : ∀ w ∈ A.toSubmodule, aeval (ρ z) q₁ w = 0) (k₂ : ∀ w, aeval (ρ z) q₂ w ∈ B.toSubmodule) :
    (∃ p : V →ₗ[ℂ] Y, (∀ g v, p (ρ g v) = σ g (p v)) ∧ Function.Surjective p) ∧
      ∃ s : Y →ₗ[ℂ] V, (∀ g y, s (σ g y) = ρ g (s y)) ∧ Function.Injective s := by
  let r : B.toSubmodule →ₗ[ℂ] Y := φ.toLinearEquiv.toLinearMap ∘ₗ Submodule.mkQ _
  have hr : ∀ g b, r (B.toRepresentation g b) = σ g (r b) := fun g b =>
    Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g (Submodule.Quotient.mk b)
  have hrs : Function.Surjective r := φ.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _)
  have hr0 : ∀ b, r b = 0 → (b : V) ∈ A.toSubmodule := fun b hb =>
    (Submodule.Quotient.mk_eq_zero (A.toSubmodule.comap B.toSubmodule.subtype)).1
      ((map_eq_zero_iff _ φ.toLinearEquiv.injective).1 hb)
  clear_value r
  have hval : ∀ q (b : B.toSubmodule), ((aeval (B.toRepresentation z) q b : B.toSubmodule) : V) =
      aeval (ρ z) q b := fun q b => map_aeval B.toSubmodule.subtype _ _ (fun _ => rfl) q b
  have hra : ∀ q b, r (aeval (B.toRepresentation z) q b) = q.eval c • r b := fun q b => by
    rw [map_aeval r _ _ (hr z), aeval_eigen _ c _ (hσ _)]
  have hcomm : ∀ g q v, ρ g (aeval (ρ z) q v) = aeval (ρ z) q (ρ g v) := fun g q v =>
    map_aeval (ρ g) _ _ (fun v => by
      rw [← Module.End.mul_apply, ← map_mul, hz, map_mul, Module.End.mul_apply]) q v
  constructor
  · refine ⟨r ∘ₗ LinearMap.codRestrict _ (aeval (ρ z) q₂) k₂, fun g v => ?_, fun y => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hr]
      congr 1
      exact Subtype.ext (hcomm g q₂ v).symm
    · obtain ⟨b, hb⟩ := hrs ((q₂.eval c)⁻¹ • y)
      refine ⟨b, ?_⟩
      have : LinearMap.codRestrict _ (aeval (ρ z) q₂) k₂ b = aeval (B.toRepresentation z) q₂ b :=
        Subtype.ext (hval q₂ b).symm
      rw [LinearMap.comp_apply, this, hra, hb, smul_inv_smul₀ h₂]
  · obtain ⟨r', hr'⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hrs)
    have hr'' : ∀ y, r (r' y) = y := fun y => LinearMap.congr_fun hr' y
    let s : Y →ₗ[ℂ] V := aeval (ρ z) q₁ ∘ₗ B.toSubmodule.subtype ∘ₗ r'
    have hs : ∀ b, s (r b) = aeval (ρ z) q₁ b := fun b => by
      have := k₁ _ (hr0 (r' (r b) - b) (by rw [map_sub, hr'', sub_self]))
      rw [Submodule.coe_sub, map_sub, sub_eq_zero] at this
      exact this
    refine ⟨s, fun g y => ?_, (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
    · obtain ⟨b, rfl⟩ := hrs y
      rw [← hr, hs, hs, hcomm]
      rfl
    · obtain ⟨b, rfl⟩ := hrs y
      rw [hs, ← hval] at hy
      have h3 := hra q₁ b
      rw [show aeval (B.toRepresentation z) q₁ b = 0 from Subtype.ext hy, map_zero] at h3
      exact (smul_eq_zero.1 h3.symm).resolve_left h₁
end GlobalTheory.RightEnd
