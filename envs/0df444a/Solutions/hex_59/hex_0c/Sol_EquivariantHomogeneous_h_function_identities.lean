-- Prove2me | solution 1 for EquivariantHomogeneous.h_function_identities
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:33:52.308263+00:00
-- url     : https://prove2.me/submissions/762bd74d-a8a4-4759-a253-d5b1d0af494b

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] {H : Subgroup G} (s : CosetSection H) :
    (∀ (x : G ⧸ H) (g : G), g * s.toFun x = s.toFun (g • x) * (hfun s x g : G)) ∧
    (∀ (x : G ⧸ H) (g₁ g₂ : G), hfun s x (g₁ * g₂) = hfun s (g₂ • x) g₁ * hfun s x g₂) ∧
    (∀ h : H, hfun s (QuotientGroup.mk (1 : G)) (h : G) = h) ∧
    (∀ x : G ⧸ H, hfun s (QuotientGroup.mk (1 : G)) (s.toFun x) = 1) ∧
    (∀ (x : G ⧸ H) (h : H), hfun s (QuotientGroup.mk (1 : G)) (s.toFun x * (h : G)) = h) ∧
    (∀ g : G, g = s.toFun (QuotientGroup.mk g) * (hElem s g : G)) ∧
    (∀ (g : G) (x : G ⧸ H) (k : H), g = s.toFun x * (k : G) →
      x = QuotientGroup.mk g ∧ k = hElem s g) ∧
    (∀ (g : G) (h : H), hElem s (g * (h : G)) = hElem s g * h) ∧
    (∀ x : G ⧸ H, hElem s (s.toFun x) = 1) := by
  classical
  let e : G ⧸ H := QuotientGroup.mk (1 : G)
  have acting (g : G) : g • e = QuotientGroup.mk g := by
    change QuotientGroup.mk (g * 1) = _
    rw [mul_one]
  have mkMul (g : G) (h : H) :
      (QuotientGroup.mk (g * (h : G)) : G ⧸ H) = QuotientGroup.mk g :=
    QuotientGroup.mk_mul_of_mem g h.property
  have mkH (h : H) : (QuotientGroup.mk (h : G) : G ⧸ H) = e := by
    simpa [e] using mkMul 1 h
  have atOne (g : G) : (hfun s e g : G) = (s.toFun (QuotientGroup.mk g))⁻¹ * g := by
    change (s.toFun (g • e))⁻¹ * g * s.toFun e = _
    rw [acting, show s.toFun e = 1 from s.toFun_one, mul_one]
  have rep (x : G ⧸ H) : hfun s e (s.toFun x) = 1 := by
    apply Subtype.ext
    change (hfun s e (s.toFun x) : G) = 1
    rw [atOne, s.mk_toFun, inv_mul_cancel]
  refine ⟨?_, ?_, ?_, rep, ?_, ?_, ?_, ?_, rep⟩
  · intro x g
    change _ = s.toFun (g • x) * ((s.toFun (g • x))⁻¹ * g * s.toFun x)
    group
  · intro x g₁ g₂
    apply Subtype.ext
    change (s.toFun ((g₁ * g₂) • x))⁻¹ * (g₁ * g₂) * s.toFun x = _
    change _ = ((s.toFun (g₁ • g₂ • x))⁻¹ * g₁ * s.toFun (g₂ • x)) *
      ((s.toFun (g₂ • x))⁻¹ * g₂ * s.toFun x)
    rw [mul_smul]
    group
  · intro h
    apply Subtype.ext
    change (hfun s e (h : G) : G) = h
    rw [atOne, mkH, show s.toFun e = 1 from s.toFun_one, inv_one, one_mul]
  · intro x h
    apply Subtype.ext
    change (hfun s e (s.toFun x * (h : G)) : G) = h
    rw [atOne, mkMul, s.mk_toFun, inv_mul_cancel_left]
  · intro g
    change g = s.toFun (QuotientGroup.mk g) * (hfun s e g : G)
    rw [atOne, mul_inv_cancel_left]
  · rintro _ x k rfl
    constructor
    · rw [mkMul, s.mk_toFun]
    · apply Subtype.ext
      change (k : G) = (hfun s e (s.toFun x * (k : G)) : G)
      rw [atOne, mkMul, s.mk_toFun, inv_mul_cancel_left]
  · intro g h
    apply Subtype.ext
    change (hfun s e (g * (h : G)) : G) = (hfun s e g : G) * h
    rw [atOne, atOne, mkMul, mul_assoc]

end EquivariantHomogeneous
