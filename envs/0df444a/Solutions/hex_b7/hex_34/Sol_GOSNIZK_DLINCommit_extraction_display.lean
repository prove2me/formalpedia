-- Prove2me | solution 1 for GOSNIZK.DLINCommit.extraction_display
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:06:54.353241+00:00
-- url     : https://prove2.me/submissions/d9c1ac59-8ade-413b-8072-45edb99afc37

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties

set_option autoImplicit false

namespace GOSLib
open GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

lemma pow_val_add (S : DLINSetup G GT) (x : G) (a b : ZMod S.p) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  have h : x ^ ((a.val + b.val) % S.p) = x ^ (a.val + b.val) := by
    have := pow_mod_card x (a.val + b.val); rwa [S.card_G] at this
  rw [ZMod.val_add, h, pow_add]

lemma pow_val_mul (S : DLINSetup G GT) (x : G) (a b : ZMod S.p) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  have h : x ^ ((a.val * b.val) % S.p) = x ^ (a.val * b.val) := by
    have := pow_mod_card x (a.val * b.val); rwa [S.card_G] at this
  rw [ZMod.val_mul, h, pow_mul]

lemma pow_val_add' (S : DLINSetup G GT) (x y : G) (a b : ZMod S.p) :
    y * x ^ a.val * x ^ b.val = y * x ^ (a + b).val := by
  rw [mul_assoc, pow_val_add]


lemma pow_val_inv (S : DLINSetup G GT) (x : G) (a : ZMod S.p) :
    (x ^ a.val)⁻¹ = x ^ (-a).val := by
  rw [inv_eq_iff_mul_eq_one, pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero]

lemma orderOf_g (S : DLINSetup G GT) : orderOf S.g = S.p := by
  rw [orderOf_eq_card_of_forall_mem_zpowers S.hg, Nat.card_eq_fintype_card, S.card_G]

lemma g_pow_inj (S : DLINSetup G GT) {a b : ZMod S.p} (h : S.g ^ a.val = S.g ^ b.val) : a = b := by
  rw [pow_inj_mod, orderOf_g, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h
  exact ZMod.val_injective _ h

lemma extraction (S : DLINSetup G GT) (ck : CommitKey G) (x y z : ZMod S.p)
    (hck : S.IsBindingKey ck (x, y, z)) (m r s : ZMod S.p) :
    (S.com ck m r s).2.2 * (S.com ck m r s).1 ^ (-1 / x).val * (S.com ck m r s).2.1 ^ (-1 / y).val =
      (S.g ^ z.val) ^ m.val := by
  obtain ⟨hx, hy, _, ru, sv, rfl⟩ := hck
  simp only [DLINSetup.com, DLINSetup.bindingKey, pow_val_mul S, pow_val_add S]
  congr 2
  field_simp
  ring

lemma unique (S : DLINSetup G GT) (ck : CommitKey G) (xk : ZMod S.p × ZMod S.p × ZMod S.p)
    (hck : S.IsBindingKey ck xk) :
    Function.Bijective
      (fun mrs : ZMod S.p × ZMod S.p × ZMod S.p => S.com ck mrs.1 mrs.2.1 mrs.2.2) := by
  obtain ⟨x, y, z⟩ := xk
  obtain ⟨hx, hy, hz, ru, sv, rfl⟩ := hck
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, r, s⟩ ⟨m', r', s'⟩ h
    simp only [DLINSetup.com, DLINSetup.bindingKey, pow_val_mul S, pow_val_add S,
      Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := g_pow_inj S h1
    have e2 := g_pow_inj S h2
    have e3 := g_pow_inj S h3
    have a1 : ru * m + r = ru * m' + r' := by
      apply mul_left_cancel₀ hx; linear_combination e1
    have a2 : sv * m + s = sv * m' + s' := by
      apply mul_left_cancel₀ hy; linear_combination e2
    have hm : m = m' := by
      apply mul_left_cancel₀ hz; linear_combination e3 - a1 - a2
    subst hm
    have hr : r = r' := by linear_combination a1
    have hs : s = s' := by linear_combination a2
    subst hr hs; rfl
  · simp only [Fintype.card_prod, ZMod.card, S.card_G]

lemma wi_same (S : DLINSetup G GT) (ck : CommitKey G) (ru sv : ZMod S.p)
    (hck : S.IsHidingKey ck (ru, sv)) (r₀ s₀ t : ZMod S.p) :
    S.P01 ck 0 (r₀, s₀) t =
      S.P01 ck 1 (r₀ - ru, s₀ - sv) (t + r₀ * (s₀ - sv) - s₀ * (r₀ - ru)) := by
  obtain ⟨x, y, _, _, rfl⟩ := hck
  simp only [DLINSetup.P01, DLINSetup.hidingKey, pow_val_mul S, pow_val_add S, Proof01.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 2; ring)

end GOSLib

open GOSNIZK.DLINCommit in
theorem solution {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]
    (S : DLINSetup G GT) (ck : CommitKey G) (x y z : ZMod S.p)
    (hck : S.IsBindingKey ck (x, y, z)) (m r s : ZMod S.p) :
    (S.com ck m r s).2.2 * (S.com ck m r s).1 ^ (-1 / x).val * (S.com ck m r s).2.1 ^ (-1 / y).val =
      (S.g ^ z.val) ^ m.val :=
  GOSLib.extraction S ck x y z hck m r s
