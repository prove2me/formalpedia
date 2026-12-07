-- Prove2me | solution 1 for CityOkamoto.okamoto_wi
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:03.595597+00:00
-- url     : https://prove2.me/submissions/014c9bd4-3679-43c7-8d80-bd16ee7ee613

import Mathlib
import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity CityOkamoto

namespace OkaPfWI

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma bind_reparam {α β : Type*} [Fintype α] [Nonempty α] {σ : α → α}
    (hσ : Function.Bijective σ) (f : α → PMF β) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype α).bind (fun a => f (σ a)) := by
  conv_lhs => rw [← map_uniform_of_bijective hσ]
  rw [PMF.bind_map]; rfl


lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

variable {St : Type*}

lemma session_canon [NeZero p] (ho : orderOf g = p) (w x₁ x₂ : ZMod p)
    (A : OkamotoActiveImpersonator G p St) (st : St) :
    okaSession g (g ^ w.val) x₁ x₂ A st =
      (PMF.uniformOfFintype (ZMod p)).bind fun c =>
        (A.challenge st (g ^ c.val)).bind fun eSt =>
          (PMF.uniformOfFintype (ZMod p)).bind fun s =>
            A.receive eSt.2 (c - w * s + eSt.1 * (x₁ + w * x₂), s) := by
  unfold okaSession
  rw [PMF.bind_comm]
  have h1 : ∀ r₂ : ZMod p, ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
      (A.challenge st (g ^ r₁.val * (g ^ w.val) ^ r₂.val)).bind fun eSt =>
        A.receive eSt.2 (r₁ + eSt.1 * x₁, r₂ + eSt.1 * x₂)) =
      (PMF.uniformOfFintype (ZMod p)).bind fun c =>
      (A.challenge st (g ^ c.val)).bind fun eSt =>
        A.receive eSt.2 (c - w * r₂ + eSt.1 * x₁, r₂ + eSt.1 * x₂) := by
    intro r₂
    rw [bind_reparam (Equiv.addRight (-(w * r₂))).bijective]
    congr 1; funext c
    simp only [Equiv.coe_addRight, gpow_mul ho, ← gpow_add ho]
    congr 2
    · congr 2; ring
    · funext eSt; congr 2; ring
  simp_rw [h1]
  rw [PMF.bind_comm]
  congr 1; funext c
  rw [PMF.bind_comm]
  congr 1; funext eSt
  rw [bind_reparam (Equiv.addRight (-(eSt.1 * x₂))).bijective]
  congr 1; funext s
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

theorem okamoto_wi [NeZero p] (hg : IsCyclicGroupOfOrder g p) (g₂ : G) (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * g₂ ^ x₂.val = g ^ y₁.val * g₂ ^ y₂.val)
    (A : OkamotoActiveImpersonator G p St) :
    okaView g g₂ x₁ x₂ A = okaView g g₂ y₁ y₂ A := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  have hu : x₁ + w * x₂ = y₁ + w * y₂ := by
    have := hxy
    simp only [gpow_mul ho, ← gpow_add ho] at this
    have := gpow_injective ho this
    linear_combination this
  have hs : okaSession g (g ^ w.val) x₁ x₂ A = okaSession g (g ^ w.val) y₁ y₂ A := by
    funext st; rw [session_canon ho, session_canon ho, hu]
  have hk : ∀ k, okaSessions g (g ^ w.val) x₁ x₂ A k = okaSessions g (g ^ w.val) y₁ y₂ A k := by
    intro k; induction k with
    | zero => funext st; rfl
    | succ k ih => funext st; simp only [okaSessions, ih, hs]
  unfold okaView
  rw [hxy, hk]

end OkaPfWI

open CityOkamoto CryptologyCity

theorem solution {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (g₂ : G) (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * g₂ ^ x₂.val = g ^ y₁.val * g₂ ^ y₂.val)
    {St : Type*} (A : OkamotoActiveImpersonator G p St) :
    okaView g g₂ x₁ x₂ A = okaView g g₂ y₁ y₂ A :=
  OkaPfWI.okamoto_wi hg g₂ x₁ x₂ y₁ y₂ hxy A

