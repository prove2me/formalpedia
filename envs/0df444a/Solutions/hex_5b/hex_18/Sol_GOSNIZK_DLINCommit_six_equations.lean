-- Prove2me | solution 1 for GOSNIZK.DLINCommit.six_equations
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:08:22.158563+00:00
-- url     : https://prove2.me/submissions/d95e3991-7575-45b0-a682-63a6d3bf3b27

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties

set_option autoImplicit false

namespace GOSSix
open GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

section generic
variable {H : Type*} [CommGroup H] [Fintype H] {p : ℕ}

lemma pv_add [NeZero p] (hc : Fintype.card H = p) (x : H) (a b : ZMod p) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  have h : x ^ ((a.val + b.val) % p) = x ^ (a.val + b.val) := by
    have := pow_mod_card x (a.val + b.val); rwa [hc] at this
  rw [ZMod.val_add, h, pow_add]

lemma pv_mul (hc : Fintype.card H = p) (x : H) (a b : ZMod p) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  have h : x ^ ((a.val * b.val) % p) = x ^ (a.val * b.val) := by
    have := pow_mod_card x (a.val * b.val); rwa [hc] at this
  rw [ZMod.val_mul, h, pow_mul]

lemma pv_inv [NeZero p] (hc : Fintype.card H = p) (x : H) (a : ZMod p) :
    (x ^ a.val)⁻¹ = x ^ (-a).val := by
  rw [inv_eq_iff_mul_eq_one, pv_add hc, add_neg_cancel, ZMod.val_zero, pow_zero]

lemma pv_inj [NeZero p] (hc : Fintype.card H = p) {x : H} (hx : ∀ y : H, y ∈ Subgroup.zpowers x)
    {a b : ZMod p} (h : x ^ a.val = x ^ b.val) : a = b := by
  have ho : orderOf x = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card, hc]
  rw [pow_inj_mod, ho, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h
  exact ZMod.val_injective _ h
end generic

lemma e_pow (S : DLINSetup G GT) (a b : ZMod S.p) :
    S.e (S.g ^ a.val) (S.g ^ b.val) = (S.e S.g S.g) ^ (a * b).val := by
  rw [map_pow, map_pow, MonoidHom.pow_apply, pv_mul S.card_GT]

lemma e_g_pow (S : DLINSetup G GT) (b : ZMod S.p) :
    S.e S.g (S.g ^ b.val) = (S.e S.g S.g) ^ b.val := by
  rw [map_pow]

lemma six (S : DLINSetup G GT) (ck : CommitKey G) (xk : ZMod S.p × ZMod S.p × ZMod S.p)
    (hck : S.IsBindingKey ck xk) (c : G × G × G) (π : Proof01 G)
    (r₀ s₀ t₀ r₁ s₁ t₁ : ZMod S.p)
    (h₀ : c = (ck.f ^ r₀.val, ck.h ^ s₀.val, S.g ^ t₀.val))
    (h₁ : c = (ck.u * ck.f ^ r₁.val, ck.v * ck.h ^ s₁.val, ck.w * S.g ^ t₁.val))
    (m₁₁ m₁₂ m₁₃ m₂₁ m₂₂ m₂₃ : ZMod S.p)
    (hπ : π = ⟨ck.f ^ m₁₁.val, ck.h ^ m₁₂.val, S.g ^ m₁₃.val,
               ck.f ^ m₂₁.val, ck.h ^ m₂₂.val, S.g ^ m₂₃.val⟩)
    (hV : S.V01 ck c π) :
    m₁₁ = r₀ * r₁ ∧ m₂₂ = s₀ * s₁ ∧ m₁₃ + m₂₃ = t₀ * t₁ ∧
      m₁₂ + m₂₁ = r₀ * s₁ + s₀ * r₁ ∧
      m₁₃ + (m₁₁ + m₂₁) = r₀ * t₁ + t₀ * r₁ ∧
      m₂₃ + (m₁₂ + m₂₂) = s₀ * t₁ + t₀ * s₁ := by
  obtain ⟨x, y, z⟩ := xk
  obtain ⟨hx, hy, hz, ru, sv, rfl⟩ := hck
  have hG := S.card_G
  have hT := S.card_GT
  -- relations between the two openings
  have hrel := h₀.symm.trans h₁
  simp only [DLINSetup.bindingKey, pv_mul hG, pv_add hG, Prod.mk.injEq] at hrel
  obtain ⟨q1, q2, q3⟩ := hrel
  have e1 := pv_inj hG S.hg q1
  have e2 := pv_inj hG S.hg q2
  have e3 := pv_inj hG S.hg q3
  have R1 : r₀ = ru + r₁ := by apply mul_left_cancel₀ hx; linear_combination e1
  have R2 : s₀ = sv + s₁ := by apply mul_left_cancel₀ hy; linear_combination e2
  subst h₀ hπ
  simp only [DLINSetup.V01, DLINSetup.bindingKey, pv_mul hG, pv_add hG, pv_inv hG, e_pow, e_g_pow,
    pv_add hT] at hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have f1 := pv_inj hT S.he v1
  have f2 := pv_inj hT S.he v2
  have f3 := pv_inj hT S.he v3
  have f4 := pv_inj hT S.he v4
  have f5 := pv_inj hT S.he v5
  have f6 := pv_inj hT S.he v6
  have hxx : x * x ≠ 0 := mul_ne_zero hx hx
  have hyy : y * y ≠ 0 := mul_ne_zero hy hy
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hxx; linear_combination f1 + x * x * r₀ * R1
  · apply mul_left_cancel₀ hyy; linear_combination f3 + y * y * s₀ * R2
  · linear_combination f5 + t₀ * e3
  · apply mul_left_cancel₀ hxy; linear_combination f2 + x * y * r₀ * R2 + x * y * s₀ * R1
  · apply mul_left_cancel₀ hx; linear_combination f4 + x * r₀ * e3 + x * t₀ * R1
  · apply mul_left_cancel₀ hy; linear_combination f6 + y * s₀ * e3 + y * t₀ * R2

end GOSSix

open GOSNIZK.DLINCommit in
theorem solution {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]
    (S : DLINSetup G GT) (ck : CommitKey G) (xk : ZMod S.p × ZMod S.p × ZMod S.p)
    (hck : S.IsBindingKey ck xk) (c : G × G × G) (π : Proof01 G)
    (r₀ s₀ t₀ r₁ s₁ t₁ : ZMod S.p)
    (h₀ : c = (ck.f ^ r₀.val, ck.h ^ s₀.val, S.g ^ t₀.val))
    (h₁ : c = (ck.u * ck.f ^ r₁.val, ck.v * ck.h ^ s₁.val, ck.w * S.g ^ t₁.val))
    (m₁₁ m₁₂ m₁₃ m₂₁ m₂₂ m₂₃ : ZMod S.p)
    (hπ : π = ⟨ck.f ^ m₁₁.val, ck.h ^ m₁₂.val, S.g ^ m₁₃.val,
               ck.f ^ m₂₁.val, ck.h ^ m₂₂.val, S.g ^ m₂₃.val⟩)
    (hV : S.V01 ck c π) :
    m₁₁ = r₀ * r₁ ∧ m₂₂ = s₀ * s₁ ∧ m₁₃ + m₂₃ = t₀ * t₁ ∧
      m₁₂ + m₂₁ = r₀ * s₁ + s₀ * r₁ ∧
      m₁₃ + (m₁₁ + m₂₁) = r₀ * t₁ + t₀ * r₁ ∧
      m₂₃ + (m₁₂ + m₂₂) = s₀ * t₁ + t₀ * s₁ :=
  GOSSix.six S ck xk hck c π r₀ s₀ t₀ r₁ s₁ t₁ h₀ h₁ m₁₁ m₁₂ m₁₃ m₂₁ m₂₂ m₂₃ hπ hV
