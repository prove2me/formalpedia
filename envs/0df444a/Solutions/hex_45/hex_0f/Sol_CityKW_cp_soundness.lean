-- Prove2me | solution 1 for CityKW.cp_soundness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:26:58.931491+00:00
-- url     : https://prove2.me/submissions/f990352b-5de2-41c7-8008-43ddd1199a09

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

lemma pure_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

lemma bind_le {α β : Type*} (q : PMF α) (f : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ a ∈ q.support, f a b ≤ c) : q.bind f b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, q a * f a b ≤ ∑' a, q a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : q a = 0
        · simp [ha]
        · exact by gcongr; exact h a ((PMF.mem_support_iff q a).2 ha)
    _ = c := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]

lemma sum_good_le {ι : Type*} (C : Finset ι) (good : ι → Prop) [DecidablePred good]
    (huniq : ∀ e e', good e → good e' → e = e') (f : ι → ℝ≥0∞)
    (hf : ∀ e, f e ≤ if good e then 1 else 0) :
    ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e ≤ (C.card : ℝ≥0∞)⁻¹ := by
  calc ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e
      ≤ ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * (if good e then 1 else 0) :=
        Finset.sum_le_sum fun e _ => by gcongr; exact hf e
    _ = (C.card : ℝ≥0∞)⁻¹ * ((C.filter good).card : ℝ≥0∞) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ (C.card : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        have : (C.filter good).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          huniq a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
        exact_mod_cast this
    _ = _ := mul_one _

lemma good_unique {G : Type*} [Group G] [DecidableEq G] {g : G} {p : ℕ} [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) {h X Y : G} (hDH : ¬ IsDHTuple g h X Y p) (u w : G)
    (e e' : ZMod p) (h1 : ∃ s, cpAccepts g h X Y u w e s = true)
    (h2 : ∃ s, cpAccepts g h X Y u w e' s = true) : e = e' := by
  by_contra hne
  obtain ⟨s, hs⟩ := h1
  obtain ⟨s', hs'⟩ := h2
  obtain ⟨hx, hy⟩ := cp_ss hg h X Y u w e s e' s' hs hs' hne
  exact hDH ⟨_, hx, hy⟩

end KWCPPf

namespace KWCPPf

theorem cp_sound' {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) {St : Type*} (P : CPProver G p St) :
    cpSoundGame g h X Y p C hC P true ≤ (C.card : ℝ≥0∞)⁻¹ := by
  classical
  unfold cpSoundGame
  refine bind_le _ _ _ _ fun uvSt _ => ?_
  rw [bind_finset_eq_sum]
  refine sum_good_le C (fun e => ∃ s, cpAccepts g h X Y uvSt.1 uvSt.2.1 e s = true)
    (good_unique hg hDH _ _) _ fun e => ?_
  split_ifs with hgood
  · exact PMF.coe_le_one _ _
  · refine bind_le _ _ _ _ fun s _ => ?_
    have : cpAccepts g h X Y uvSt.1 uvSt.2.1 e s = false := by
      simpa using fun h' => hgood ⟨s, h'⟩
    rw [this]; simp

end KWCPPf

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) {St : Type*} (P : CPProver G p St) :
    cpSoundGame g h X Y p C hC P true ≤ (C.card : ℝ≥0∞)⁻¹ :=
  KWCPPf.cp_sound' g p hg C hC h X Y hDH P

