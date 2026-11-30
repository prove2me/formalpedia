-- Prove2me | solution 1 for EquivariantHomogeneous.kernel_lifting_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:41:36.781919+00:00
-- url     : https://prove2.me/submissions/be360f41-aa86-4dd3-897a-b7f865f66d8a

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (s₁ : CosetSection H₁) (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂) :
    (∀ (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (g : G) (h₁ : H₁),
      liftKernel s₁ ρ₁ κ (g * (h₁ : G)) = (liftKernel s₁ ρ₁ κ g).comp (ρ₁ h₁)) ∧
    (∀ κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂,
      (∀ (g : G) (h₂ : H₂),
        liftKernel s₁ ρ₁ κ ((h₂ : G) * g) = (ρ₂ h₂).comp (liftKernel s₁ ρ₁ κ g)) ↔
      κ ∈ kernelsC s₁ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, liftKernel s₁ ρ₁ κ ∈ kernelsG ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsG ρ₁ ρ₂, (fun x => κ (s₁.toFun x)) ∈ kernelsC s₁ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, (fun x => liftKernel s₁ ρ₁ κ (s₁.toFun x)) = κ) ∧
    (∀ κ ∈ kernelsG ρ₁ ρ₂, liftKernel s₁ ρ₁ (fun x => κ (s₁.toFun x)) = κ) := by
  classical
  let e : G ⧸ H₁ := QuotientGroup.mk (1 : G)
  have he (g : G) : (hElem s₁ g : G) = (s₁.toFun (QuotientGroup.mk g))⁻¹ * g := by
    change (s₁.toFun (QuotientGroup.mk (g*1)))⁻¹ * g * s₁.toFun (QuotientGroup.mk 1) = _
    rw [mul_one, s₁.toFun_one, mul_one]
  have rep (x : G ⧸ H₁) : hElem s₁ (s₁.toFun x) = 1 := by
    apply Subtype.ext
    change (hElem s₁ (s₁.toFun x) : G) = 1
    rw [he, s₁.mk_toFun, inv_mul_cancel]
  have dec (g : G) : s₁.toFun (QuotientGroup.mk g) * (hElem s₁ g : G) = g := by rw [he, mul_inv_cancel_left]
  have hr (g : G) (h : H₁) : hElem s₁ (g * h) = hElem s₁ g * h := by
    apply Subtype.ext
    change (hElem s₁ (g * (h : G)) : G) = (hElem s₁ g : G) * h
    rw [he, he, QuotientGroup.mk_mul_of_mem g h.property, mul_assoc]
  have hp (a b : G) : hElem s₁ (a*b) = hfun s₁ (QuotientGroup.mk b) a * hElem s₁ b := by
    apply Subtype.ext
    change (hElem s₁ (a*b) : G) = ((s₁.toFun (QuotientGroup.mk (a*b)))⁻¹*a*s₁.toFun (QuotientGroup.mk b))*(hElem s₁ b : G)
    rw [he, he]
    group
  have evalRep (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (x : G ⧸ H₁) :
      liftKernel s₁ ρ₁ κ (s₁.toFun x) = κ x := by simp [liftKernel,s₁.mk_toFun,rep,Module.End.one_eq_id]
  have right (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (g : G) (h : H₁) :
      liftKernel s₁ ρ₁ κ (g*h) = (liftKernel s₁ ρ₁ κ g).comp (ρ₁ h) := by
    ext v
    simp [liftKernel,hr,QuotientGroup.mk_mul_of_mem g h.property,Module.End.mul_apply]
  have iffLeft (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) :
      (∀ (g : G) (h : H₂), liftKernel s₁ ρ₁ κ (h*g) = (ρ₂ h).comp (liftKernel s₁ ρ₁ κ g)) ↔
        κ ∈ kernelsC s₁ ρ₁ ρ₂ := by
    constructor
    · intro L h x
      let k := hfun s₁ x (h:G)
      have proj : (QuotientGroup.mk ((h:G)*s₁.toFun x) : G ⧸ H₁) = (h:G) • x := by
        change (h:G) • (QuotientGroup.mk (s₁.toFun x) : G ⧸ H₁) = _
        rw [s₁.mk_toFun]
      have hc : hElem s₁ ((h:G)*s₁.toFun x) = k := by rw [hp, s₁.mk_toFun, rep, mul_one]
      have E := L (s₁.toFun x) h
      rw [evalRep] at E
      ext v
      have point := LinearMap.congr_fun E ((ρ₁ k⁻¹) v)
      simpa [liftKernel, proj, hc, ← Module.End.mul_apply, ← map_mul, k] using point
    · intro K g h
      change ∀ (h : H₂) (x : G ⧸ H₁), _ at K
      ext v
      change κ ((h:G) • (QuotientGroup.mk g : G ⧸ H₁)) (ρ₁ (hElem s₁ ((h:G)*g)) v) = _
      rw [K, hp, map_mul]
      simp only [liftKernel, LinearMap.comp_apply, Module.End.mul_apply]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have recG (κ : G → V₁ →ₗ[ℝ] V₂) (K : κ ∈ kernelsG ρ₁ ρ₂) (g : G) :
      liftKernel s₁ ρ₁ (fun x => κ (s₁.toFun x)) g = κ g := by
    have E := K (s₁.toFun (QuotientGroup.mk g)) (hElem s₁ g) 1
    simpa [liftKernel,dec,Module.End.one_eq_id] using E.symm
  refine ⟨right,iffLeft,?_,?_,fun κ _ => funext (evalRep κ),fun κ K => funext (recG κ K)⟩
  · intro κ K g h₁ h₂
    rw [right,(iffLeft κ).mpr K]
    rfl
  · intro κ K
    apply (iffLeft _).mp
    intro g h
    rw [recG κ K, recG κ K]
    simpa [Module.End.one_eq_id] using K g 1 h

end EquivariantHomogeneous
