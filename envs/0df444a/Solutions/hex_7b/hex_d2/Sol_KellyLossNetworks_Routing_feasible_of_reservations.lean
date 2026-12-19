-- Prove2me | solution 1 for KellyLossNetworks.Routing.feasible_of_reservations
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:20:10.609594+00:00
-- url     : https://prove2.me/submissions/0eab6e0d-2a13-43e5-afd7-6fae2e6c2ea1

import Mathlib
import Definitions.hex_f4.hex_dd.Def_KellyLossNetworks_Routing_Model

open KellyLossNetworks.Routing

private theorem three_le {K : ℕ} (e : Edge K) (k : Fin K) (hk : k ∉ e.1) : 3 ≤ K := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hz
    simp only [Sym2.mem_iff, not_or] at hk
    have : ({a, b, k} : Finset (Fin K)).card = 3 := by
      rw [Finset.card_eq_three]; exact ⟨a, b, k, hab, Ne.symm hk.1, Ne.symm hk.2, rfl⟩
    calc 3 = _ := this.symm
      _ ≤ Fintype.card (Fin K) := Finset.card_le_univ _
      _ = K := Fintype.card_fin K

private theorem exists_detour {K : ℕ} (e : Edge K) (k : Fin K) (hk : k ∉ e.1) :
    ∃ g, OnDetour e k g := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h a b =>
    simp only [Sym2.mem_iff, not_or] at hk
    refine ⟨⟨s(a, k), ?_⟩, ?_⟩
    · simp [Sym2.mk_isDiag_iff]; exact Ne.symm hk.1
    · refine ⟨?_, a, by simp, rfl⟩
      simpa [Sym2.mem_iff] using hk

open Classical in
private theorem reserve_nonneg {K : ℕ} (C D : ℝ) (hD : 0 < D) (x : Edge K → ℝ) (e : Edge K)
    (k : Fin K) : 0 ≤ reserve C D x e k := by
  unfold reserve
  split_ifs with hk
  · exact le_refl _
  · have := three_le e k hk
    have h2 : (0:ℝ) ≤ (K:ℝ) - 2 := by
      have : (3:ℝ) ≤ K := by exact_mod_cast this
      linarith
    apply div_nonneg
    · exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg (fun g _ => le_max_right _ _))
    · exact mul_nonneg h2 hD.le

open Classical in
private theorem reserve_zero {K : ℕ} (C D : ℝ) (x : Edge K → ℝ) (e : Edge K) (k : Fin K)
    (g : Edge K) (hg : OnDetour e k g) (hxg : C ≤ x g) : reserve C D x e k = 0 := by
  unfold reserve
  split_ifs with hk
  · rfl
  · have hmem : g ∈ Finset.univ.filter (OnDetour e k) := by simp [hg]
    have h0 : max (C - x g) 0 = 0 := by
      apply max_eq_right; linarith
    have : (∏ g ∈ Finset.univ.filter (OnDetour e k), max (C - x g) 0) = 0 :=
      Finset.prod_eq_zero hmem h0
    rw [this]; simp

open Classical in
theorem solution {K : ℕ} (C D : ℝ) (hD : 0 < D) (x : Edge K → ℝ)
    (hx : ∀ e, 0 ≤ x e)
    (hexcess : ∀ e, C < x e → x e - C ≤ ∑ k, reserve C D x e k)
    (hspare : ∀ g, x g < C →
      ∑ e, ∑ k, (if OnDetour e k g then reserve C D x e k else 0) ≤ C - x g) :
    Feasible C x := by
  have hS : ∀ e, 0 ≤ ∑ k, reserve C D x e k :=
    fun e => Finset.sum_nonneg (fun k _ => reserve_nonneg C D hD x e k)
  by_cases hC : 0 ≤ C
  · set θ : Edge K → ℝ := fun e =>
      if C < x e then (x e - C) / ∑ k, reserve C D x e k else 0 with hθ
    have hθnn : ∀ e, 0 ≤ θ e := by
      intro e
      simp only [hθ]
      split_ifs with h
      · exact div_nonneg (by linarith) (hS e)
      · exact le_refl _
    have hθle : ∀ e, θ e ≤ 1 := by
      intro e
      simp only [hθ]
      split_ifs with h
      · have hpos : 0 < ∑ k, reserve C D x e k := lt_of_lt_of_le (by linarith) (hexcess e h)
        rw [div_le_one hpos]
        exact hexcess e h
      · exact zero_le_one
    have hθsum : ∀ e, ∑ k, θ e * reserve C D x e k = if C < x e then x e - C else 0 := by
      intro e
      rw [← Finset.mul_sum]
      simp only [hθ]
      split_ifs with h
      · have hpos : 0 < ∑ k, reserve C D x e k := lt_of_lt_of_le (by linarith) (hexcess e h)
        field_simp
      · simp
    have hdet0 : ∀ g, C ≤ x g → detourLoad (fun e k => θ e * reserve C D x e k) g = 0 := by
      intro g hg
      unfold detourLoad
      apply Finset.sum_eq_zero
      intro e _
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hd
      · show θ e * reserve C D x e k = 0
        rw [reserve_zero C D x e k g hd hg, mul_zero]
      · rfl
    refine ⟨fun e k => θ e * reserve C D x e k, ?_, ?_, ?_, ?_⟩
    · intro e k
      exact mul_nonneg (hθnn e) (reserve_nonneg C D hD x e k)
    · intro e k hk
      have : reserve C D x e k = 0 := by
        unfold reserve; rw [if_pos hk]
      simp [this]
    · intro e
      simp only []
      rw [hθsum e]
      split_ifs with h
      · linarith
      · exact hx e
    · intro g
      simp only []
      rw [hθsum g]
      by_cases h1 : C < x g
      · rw [if_pos h1, hdet0 g h1.le]
        linarith
      · rw [if_neg h1]
        by_cases h2 : x g < C
        · have hle : detourLoad (fun e k => θ e * reserve C D x e k) g ≤
              ∑ e, ∑ k, (if OnDetour e k g then reserve C D x e k else 0) := by
            unfold detourLoad
            apply Finset.sum_le_sum
            intro e _
            apply Finset.sum_le_sum
            intro k _
            split_ifs with hd
            · have := reserve_nonneg C D hD x e k
              nlinarith [hθle e, hθnn e]
            · exact le_refl _
          have := hspare g h2
          linarith
        · have : C ≤ x g := not_lt.mp h2
          rw [hdet0 g this]
          linarith [not_lt.mp h1]
  · push Not at hC
    refine ⟨fun _ _ => 0, fun _ _ => le_refl _, fun _ _ _ => rfl, fun e => ?_, fun g => ?_⟩
    · simpa using hx e
    · exfalso
      have hg : C < x g := by linarith [hx g]
      have h1 := hexcess g hg
      have h2 : ∑ k, reserve C D x g k = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k ∈ g.1
        · unfold reserve; rw [if_pos hk]
        · obtain ⟨g', hg'⟩ := exists_detour g k hk
          exact reserve_zero C D x g k g' hg' (by linarith [hx g'])
      linarith
