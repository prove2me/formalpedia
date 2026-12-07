-- Prove2me | solution 1 for CityKW.cp_hvzk
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:26:58.365348+00:00
-- url     : https://prove2.me/submissions/e5272661-ac3c-4a52-9d2c-08071b269177

import Mathlib
import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CityKW CryptologyCity

namespace KWCPPf

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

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

lemma cp_ss [DecidableEq G] [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h X Y u v : G)
    (e s e' s' : ZMod p)
    (h₁ : cpAccepts g h X Y u v e s = true) (h₂ : cpAccepts g h X Y u v e' s' = true)
    (hne : e ≠ e') :
    X = g ^ ((s - s') * (e - e')⁻¹).val ∧ Y = h ^ ((s - s') * (e - e')⁻¹).val := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  obtain ⟨a, rfl⟩ := exists_gpow hg X
  obtain ⟨b, rfl⟩ := exists_gpow hg Y
  obtain ⟨c, rfl⟩ := exists_gpow hg u
  obtain ⟨d, rfl⟩ := exists_gpow hg v
  simp only [cpAccepts, decide_eq_true_eq, gpow_mul ho, ← gpow_add ho] at h₁ h₂ ⊢
  have e₁ := gpow_injective ho h₁.1
  have e₂ := gpow_injective ho h₂.1
  have f₁ := gpow_injective ho h₁.2
  have f₂ := gpow_injective ho h₂.2
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  constructor
  · congr 2
    linear_combination (-(e - e')⁻¹) * (e₁ - e₂) - a * hd'
  · congr 2
    linear_combination (-(e - e')⁻¹) * (f₁ - f₂) - b * hd'

end KWCPPf

namespace KWCPPf

theorem cp_hvzk' {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (h : G)
    (x : ZMod p) :
    cpHonestTranscript g h p C hC x = cpSimTranscript g h p C hC (g ^ x.val) (h ^ x.val) := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  unfold cpHonestTranscript cpSimTranscript
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)), PMF.bind_comm (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext e
  have hbij : Function.Bijective fun r : ZMod p => r + e * x := (Equiv.addRight _).bijective
  have hU := map_uniform_of_bijective hbij
  conv_rhs => rw [← hU, PMF.bind_map]
  congr 1; funext r
  simp only [Function.comp_apply]
  simp only [gpow_mul ho, ← gpow_neg ho, ← gpow_add ho]
  have e1 : r + e * x + -(x * e) = r := by ring
  have e2 : w * (r + e * x) + -(w * x * e) = w * r := by ring
  rw [e1, e2]

end KWCPPf

theorem solution {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (h : G)
    (x : ZMod p) :
    cpHonestTranscript g h p C hC x = cpSimTranscript g h p C hC (g ^ x.val) (h ^ x.val) :=
  KWCPPf.cp_hvzk' g p hg C hC h x

