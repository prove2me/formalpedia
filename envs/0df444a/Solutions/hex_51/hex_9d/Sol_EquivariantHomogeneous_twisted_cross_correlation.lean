-- Prove2me | solution 1 for EquivariantHomogeneous.twisted_cross_correlation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:38:50.574135+00:00
-- url     : https://prove2.me/submissions/56bc8f20-1741-4690-8ade-fab28b9b3f58

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] [Fintype G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (s₁ : CosetSection H₁) (s₂ : CosetSection H₂)
    (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂)
    (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (hκ : κ ∈ kernelsC s₁ ρ₁ ρ₂)
    (f : G ⧸ H₁ → V₁) (x : G ⧸ H₂) :
    unliftSection s₂ (corr (liftKernel s₁ ρ₁ κ) (liftSection s₁ ρ₁ f)) x =
        quotientIntegral H₁ (fun y => liftKernel s₁ ρ₁ κ ((s₂.toFun x)⁻¹ * s₁.toFun y) (f y)) ∧
    unliftSection s₂ (corr (liftKernel s₁ ρ₁ κ) (liftSection s₁ ρ₁ f)) x =
        quotientIntegral H₁ (fun y =>
          κ ((s₂.toFun x)⁻¹ • y) (ρ₁ (hElem s₁ ((s₂.toFun x)⁻¹ * s₁.toFun y)) (f y))) := by
  classical
  have he (g : G) : (hElem s₁ g : G) = (s₁.toFun (QuotientGroup.mk g))⁻¹ * g := by
    change (s₁.toFun (QuotientGroup.mk (g*1)))⁻¹ * g * s₁.toFun (QuotientGroup.mk 1) = _
    rw [mul_one, s₁.toFun_one, mul_one]
  have dec (g : G) : s₁.toFun (QuotientGroup.mk g) * (hElem s₁ g : G) = g := by rw [he, mul_inv_cancel_left]
  have hr (g : G) (h : H₁) : hElem s₁ (g * h) = hElem s₁ g * h := by
    apply Subtype.ext
    change (hElem s₁ (g * (h : G)) : G) = (hElem s₁ g : G) * h
    rw [he, he, QuotientGroup.mk_mul_of_mem g h.property, mul_assoc]
  have right (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (g : G) (h : H₁) :
      liftKernel s₁ ρ₁ κ (g*h) = (liftKernel s₁ ρ₁ κ g).comp (ρ₁ h) := by
    ext v
    simp [liftKernel,hr,QuotientGroup.mk_mul_of_mem g h.property,Module.End.mul_apply]

  let a := (s₂.toFun x)⁻¹
  have first : unliftSection s₂ (corr (liftKernel s₁ ρ₁ κ) (liftSection s₁ ρ₁ f)) x =
      quotientIntegral H₁ (fun y => liftKernel s₁ ρ₁ κ (a * s₁.toFun y) (f y)) := by
    apply Finset.sum_congr rfl
    intro g _
    let y : G ⧸ H₁ := QuotientGroup.mk g
    have fac : a*g = (a*s₁.toFun y)*(hElem s₁ g : G) := by simpa [y, mul_assoc] using congrArg (a * ·) (dec g).symm
    change liftKernel s₁ ρ₁ κ (a*g) (ρ₁ (hElem s₁ g)⁻¹ (f y)) = _
    rw [fac,right]
    simp [← Module.End.mul_apply, ← map_mul,y]
  refine ⟨first, first.trans ?_⟩
  apply Finset.sum_congr rfl
  intro g _
  let y : G ⧸ H₁ := QuotientGroup.mk g
  have proj : (QuotientGroup.mk (a*s₁.toFun y) : G ⧸ H₁) = a • y := by
    change a • (QuotientGroup.mk (s₁.toFun y) : G ⧸ H₁) = _
    rw [s₁.mk_toFun]
  change κ (QuotientGroup.mk (a*s₁.toFun y)) _ = κ (a • y) _
  rw [proj]

end EquivariantHomogeneous
