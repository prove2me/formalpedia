-- Prove2me | solution 1 for CityOkamoto.okamoto_hvzk
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:03.022041+00:00
-- url     : https://prove2.me/submissions/de8190c7-0ed4-40bc-a9ab-522de984f1c8

import Mathlib
import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity CityOkamoto

namespace OkaPfHVZK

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

theorem okamoto_hvzk [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (g₂ : G) (x₁ x₂ : ZMod p) :
    okamotoHonestTranscript g g₂ p C hC x₁ x₂ =
      okamotoSimTranscript g g₂ p C hC (g ^ x₁.val * g₂ ^ x₂.val) := by
  have swap : ∀ {T : Type _} (f : ZMod p → ZMod p → ZMod p → PMF T),
      ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ => (PMF.uniformOfFintype (ZMod p)).bind
        fun r₂ => (PMF.uniformOfFinset C hC).bind fun e => f r₁ r₂ e) =
      (PMF.uniformOfFinset C hC).bind fun e => (PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
        (PMF.uniformOfFintype (ZMod p)).bind fun r₂ => f r₁ r₂ e := by
    intro T f
    calc _ = (PMF.uniformOfFintype (ZMod p)).bind fun r₁ => (PMF.uniformOfFinset C hC).bind
          fun e => (PMF.uniformOfFintype (ZMod p)).bind fun r₂ => f r₁ r₂ e := by
            congr 1; funext r₁; exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  unfold okamotoHonestTranscript okamotoSimTranscript
  rw [swap, swap]
  congr 1; funext e
  conv_rhs => rw [bind_reparam (Equiv.addRight (e * x₁)).bijective]
  congr 1; funext r₁
  conv_rhs => rw [bind_reparam (Equiv.addRight (e * x₂)).bijective]
  congr 1; funext r₂
  simp only [Equiv.coe_addRight]
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  have ho := hg.orderOf_eq
  simp only [gpow_mul ho, ← gpow_add ho, ← gpow_neg ho]
  congr 3; ring_nf

end OkaPfHVZK

open CityOkamoto CryptologyCity

theorem solution {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (g₂ : G)
    (x₁ x₂ : ZMod p) :
    okamotoHonestTranscript g g₂ p C hC x₁ x₂ =
      okamotoSimTranscript g g₂ p C hC (g ^ x₁.val * g₂ ^ x₂.val) :=
  OkaPfHVZK.okamoto_hvzk hg C hC g₂ x₁ x₂

