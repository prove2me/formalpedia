-- Prove2me | solution 1 for KikuchiMoore.Moore.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:35:49.167101+00:00
-- url     : https://prove2.me/submissions/8ab10649-5f61-47fe-b70e-fef37d2dfa30

import Definitions.hex_92.hex_ea.Def_KikuchiMoore_Moore_Bundles

set_option autoImplicit false
open scoped BigOperators

namespace KM44
open KikuchiMoore.Moore

open Classical in
theorem count {α : Type*} [DecidableEq α] (M : Finset (Finset α)) (R : Finset α → Finset α)
    (h β : ℕ) (hM : M.card = h)
    (hbad : ∀ F ∈ M, ((M.erase F).filter (fun J => ¬Disjoint (R F) (R J))).card ≤ β)
    (hh : 2 + 2 * β ≤ h) :
    (h : ℝ) ^ 2 / 4 ≤ ((M.powersetCard 2).filter
      (fun Q => ∀ F ∈ Q, ∀ J ∈ Q, F ≠ J → Disjoint (R F) (R J))).card := by
  set DP := (M.powersetCard 2).filter
      (fun Q => ∀ F ∈ Q, ∀ J ∈ Q, F ≠ J → Disjoint (R F) (R J)) with hDP
  set D := (M ×ˢ M).filter
      (fun p : Finset α × Finset α => p.1 ≠ p.2 ∧ Disjoint (R p.1) (R p.2)) with hDdef
  have hgood : ∀ F ∈ M, h - 1 - β ≤
      (M.filter (fun J => F ≠ J ∧ Disjoint (R F) (R J))).card := by
    intro F hF
    have hsplit := Finset.card_filter_add_card_filter_not (s := M.erase F)
      (p := fun J => Disjoint (R F) (R J))
    rw [Finset.card_erase_of_mem hF, hM] at hsplit
    have e : (M.erase F).filter (fun J => Disjoint (R F) (R J))
        = M.filter (fun J => F ≠ J ∧ Disjoint (R F) (R J)) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, Ne.symm h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨⟨Ne.symm h1, h2⟩, h3⟩
    rw [e] at hsplit
    have := hbad F hF
    omega
  have hD : h * (h - 1 - β) ≤ D.card := by
    have e : D.card = ∑ F ∈ M, (M.filter (fun J => F ≠ J ∧ Disjoint (R F) (R J))).card := by
      simp only [hDdef, Finset.card_filter, Finset.sum_product]
    rw [e]
    calc h * (h - 1 - β) = ∑ _F ∈ M, (h - 1 - β) := by
          rw [Finset.sum_const, smul_eq_mul, hM]
      _ ≤ _ := Finset.sum_le_sum hgood
  have himg : D.image (fun p => ({p.1, p.2} : Finset (Finset α))) ⊆ DP := by
    intro Q hQ
    simp only [Finset.mem_image, hDdef, Finset.mem_filter, Finset.mem_product] at hQ
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab, hdis⟩, rfl⟩ := hQ
    simp only [hDP, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair hab⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro F hF J hJ hFJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF hJ
      rcases hF with rfl | rfl <;> rcases hJ with rfl | rfl
      · exact absurd rfl hFJ
      · exact hdis
      · exact hdis.symm
      · exact absurd rfl hFJ
  have hfib : ∀ Q ∈ D.image (fun p => ({p.1, p.2} : Finset (Finset α))),
      (D.filter (fun p => ({p.1, p.2} : Finset (Finset α)) = Q)).card ≤ 2 := by
    intro Q hQ
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.1 hQ
    calc _ ≤ ({(a, b), (b, a)} : Finset (Finset α × Finset α)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [hDdef, Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨_, ⟨hne, _⟩⟩, heq⟩ := hp
          have h1 : p.1 ∈ ({a, b} : Finset (Finset α)) := by rw [← heq]; simp
          have h2 : p.2 ∈ ({a, b} : Finset (Finset α)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
          rcases p with ⟨x, y⟩
          simp only at h1 h2 hne ⊢
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
      _ ≤ 2 := Finset.card_le_two
  have hDle : D.card ≤ 2 * DP.card :=
    le_trans (Finset.card_le_mul_card_image D 2 hfib)
      (Nat.mul_le_mul_left 2 (Finset.card_le_card himg))
  have hg : h ≤ 2 * (h - 1 - β) := by omega
  have key : h * h ≤ 4 * DP.card := by
    calc h * h ≤ h * (2 * (h - 1 - β)) := Nat.mul_le_mul_left h hg
      _ = 2 * (h * (h - 1 - β)) := by ring
      _ ≤ 2 * D.card := Nat.mul_le_mul_left 2 hD
      _ ≤ 2 * (2 * DP.card) := Nat.mul_le_mul_left 2 hDle
      _ = 4 * DP.card := by ring
  have key' : ((h * h : ℕ) : ℝ) ≤ ((4 * DP.card : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at key'
  nlinarith

theorem main {n l r q : ℕ} (H : Hypergraph n) (hr : 1 ≤ r)
    (hH : Uniform H (2*r+1)) (hc : Central n (2*r+1) l)
    (B : Bundle n) (hB : SpreadBundle H (2*r+1) l q B) :
    (bundleSize n (2*r+1) l q : ℝ)^2 / 4 ≤ (disjointPairs B).card := by
  obtain ⟨hq1, hqk, hcen, hsub, hcard, hmem, hspread⟩ := hB
  unfold disjointPairs
  by_cases hq : q = 1
  · convert count B.members (residual B) _ 0 hcard ?_ ?_ using 4
    · intro F hF
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro J hJ hnd
      obtain ⟨hJne, hJM⟩ := Finset.mem_erase.1 hJ
      obtain ⟨t, htF, htJ⟩ := Finset.not_disjoint_iff.1 hnd
      have cF := (hmem F hF).2
      have cJ := (hmem J hJM).2
      rw [hq] at cF cJ
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 cF
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 cJ
      have hRe : residual B F = residual B J := by
        rw [ha] at htF; rw [hb] at htJ
        simp only [Finset.mem_singleton] at htF htJ
        rw [ha, hb, ← htF, ← htJ]
      have eF : B.center ∪ residual B F = F := Finset.union_sdiff_of_subset (hmem F hF).1
      have eJ : B.center ∪ residual B J = J := Finset.union_sdiff_of_subset (hmem J hJM).1
      exact hJne (by rw [← eJ, ← eF, hRe])
    · have : 2 ≤ bundleSize n (2*r+1) l q := le_max_left _ _
      omega
  · have hq2 : 2 ≤ q := by omega
    convert count B.members (residual B) _ (q * (bundleSize n (2*r+1) l (q-1) - 2)) hcard ?_ ?_ using 4
    · intro F hF
      have hsubset : (B.members.erase F).filter
            (fun J => ¬Disjoint (residual B F) (residual B J)) ⊆
          (residual B F).biUnion
            (fun t => (B.members.filter (fun J => {t} ⊆ residual B J)).erase F) := by
        intro J hJ
        rw [Finset.mem_filter, Finset.mem_erase] at hJ
        obtain ⟨⟨hJne, hJM⟩, hnd⟩ := hJ
        obtain ⟨t, htF, htJ⟩ := Finset.not_disjoint_iff.1 hnd
        rw [Finset.mem_biUnion]
        exact ⟨t, htF, Finset.mem_erase.2 ⟨hJne,
          Finset.mem_filter.2 ⟨hJM, Finset.singleton_subset_iff.2 htJ⟩⟩⟩
      refine le_trans (Finset.card_le_card hsubset) (le_trans Finset.card_biUnion_le ?_)
      calc _ ≤ ∑ _t ∈ residual B F, (bundleSize n (2*r+1) l (q-1) - 2) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            have hlt := hspread F hF {t} (Finset.singleton_subset_iff.2 ht) (by simp)
              (by simp; omega)
            rw [Finset.card_singleton] at hlt
            have hmemF : F ∈ B.members.filter (fun J => {t} ⊆ residual B J) :=
              Finset.mem_filter.2 ⟨hF, Finset.singleton_subset_iff.2 ht⟩
            rw [Finset.card_erase_of_mem hmemF]
            omega
        _ = _ := by rw [Finset.sum_const, (hmem F hF).2, smul_eq_mul]
    · have hl : 0 < l := by have := hc.1; omega
      have hn : ((100 * (2*r+1) * l : ℕ) : ℝ) ≤ n := by exact_mod_cast hc.2
      push_cast at hn
      have hlpos : (0:ℝ) < l := by exact_mod_cast hl
      have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
      have hx : (100 * (2*(r:ℝ)+1)) ≤ (n:ℝ) / l := by rw [le_div_iff₀ hlpos]; linarith
      have hqr : (q:ℝ) ≤ 2 * r := by
        have : q ≤ 2 * r := by omega
        exact_mod_cast this
      have hx2q : 2 * (q:ℝ) ≤ (n:ℝ) / l := by linarith
      have hxpos : (0:ℝ) < (n:ℝ) / l := by linarith
      by_cases hh' : bundleSize n (2*r+1) l (q-1) ≤ 2
      · have : bundleSize n (2*r+1) l (q-1) - 2 = 0 := by omega
        rw [this]
        have : 2 ≤ bundleSize n (2*r+1) l q := le_max_left _ _
        omega
      · push_neg at hh'
        set y : ℝ := Real.rpow ((n:ℝ) / l) (((q-1 : ℕ) : ℝ) - ((2*r+1 : ℕ) : ℝ) / 2) with hydef
        have hy0 : 0 ≤ y := Real.rpow_nonneg hxpos.le _
        have hbs : bundleSize n (2*r+1) l (q-1) = max 2 ⌈y⌉₊ := rfl
        have hh'eq : bundleSize n (2*r+1) l (q-1) = ⌈y⌉₊ := by
          rw [hbs] at hh' ⊢
          rcases lt_max_iff.1 hh' with h0 | h0
          · omega
          · exact max_eq_right h0.le
        have hceil : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
        have hxy : (n:ℝ) / l * y = Real.rpow ((n:ℝ) / l) ((q:ℝ) - ((2*r+1 : ℕ) : ℝ) / 2) := by
          rw [hydef, Real.rpow_eq_pow, Real.rpow_eq_pow]
          rw [show (q:ℝ) - ((2*r+1 : ℕ) : ℝ) / 2
              = 1 + (((q-1 : ℕ) : ℝ) - ((2*r+1 : ℕ) : ℝ) / 2) by
            rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring]
          rw [Real.rpow_add hxpos, Real.rpow_one]
        have hhge : (n:ℝ) / l * y ≤ (bundleSize n (2*r+1) l q : ℝ) := by
          rw [hxy]
          have : ⌈Real.rpow ((n:ℝ) / l) ((q:ℝ) - ((2*r+1 : ℕ) : ℝ) / 2)⌉₊
              ≤ bundleSize n (2*r+1) l q := le_max_right _ _
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
        have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
        have key : (2:ℝ) + 2 * q * ((⌈y⌉₊ : ℝ) - 2) ≤ bundleSize n (2*r+1) l q := by
          nlinarith [mul_le_mul_of_nonneg_left hceil.le (by linarith : (0:ℝ) ≤ q),
            mul_le_mul_of_nonneg_right hx2q hy0]
        rw [hh'eq]
        have h2c : 2 ≤ ⌈y⌉₊ := by rw [← hh'eq]; omega
        have : ((2 + 2 * (q * (⌈y⌉₊ - 2)) : ℕ) : ℝ) ≤ bundleSize n (2*r+1) l q := by
          push_cast [Nat.cast_sub h2c]
          linarith
        exact_mod_cast this

end KM44

open KikuchiMoore.Moore in
theorem solution {n l r q : ℕ} (H : Hypergraph n) (hr : 1 ≤ r)
    (hH : Uniform H (2*r+1)) (hc : Central n (2*r+1) l)
    (B : Bundle n) (hB : SpreadBundle H (2*r+1) l q B) :
    (bundleSize n (2*r+1) l q : ℝ)^2 / 4 ≤ (disjointPairs B).card :=
  KM44.main H hr hH hc B hB

#print axioms solution
