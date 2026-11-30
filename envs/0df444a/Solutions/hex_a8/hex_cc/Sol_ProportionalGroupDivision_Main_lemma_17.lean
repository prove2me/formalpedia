-- Prove2me | solution 1 for ProportionalGroupDivision.Main.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:51.295139+00:00
-- url     : https://prove2.me/submissions/dcb687ac-1cae-419a-b70d-45486352d17b

import Mathlib
import Definitions.hex_2a.hex_b2.Def_ProportionalGroupDivision_Main_Structured

open scoped BigOperators

namespace L17aux

lemma col_bound (N : ℕ) (hN : 0 < N) (a D : ℕ → ℝ) (hD : ∀ n, 0 < D n)
    (hmono : ∀ n, n < N → D (n + 1) ≤ D n) (ha : ∀ n, 0 ≤ a n)
    (hS : ∀ n, n < N → ∑ h ∈ Finset.Ico n N, a h ≤ D n) (hDN : D N = D (N - 1)) :
    ∑ n ∈ Finset.range N, a n / D n ≤ 1 + Real.log (D 0 / D (N - 1)) := by
  set S : ℕ → ℝ := fun n => ∑ h ∈ Finset.Ico n N, a h with hSdef
  set Ψ : ℕ → ℝ := fun n => S n / D n + Real.log (D n) with hΨ
  have step : ∀ n ∈ Finset.range N, a n / D n ≤ Ψ n - Ψ (n + 1) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hsplit : S n = a n + S (n + 1) := by
      simp only [hSdef]
      exact Finset.sum_eq_sum_Ico_succ_bot hn a
    have hs0 : 0 ≤ S (n + 1) := Finset.sum_nonneg (fun h _ => ha h)
    have hs1 : S (n + 1) ≤ D (n + 1) := by
      by_cases h : n + 1 < N
      · exact hS _ h
      · have : n + 1 = N := by omega
        have hz : S (n + 1) = 0 := by
          simp only [hSdef, this, Finset.Ico_self, Finset.sum_empty]
        rw [hz]; exact (hD _).le
    have d0 := hD n
    have d1 := hD (n + 1)
    have hm := hmono n hn
    have hlog : Real.log (D (n + 1)) - Real.log (D n) ≤ D (n + 1) / D n - 1 := by
      rw [← Real.log_div d1.ne' d0.ne']
      exact Real.log_le_sub_one_of_pos (by positivity)
    have hinv : 0 ≤ 1 / D (n + 1) - 1 / D n := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le d1 hm
    have h1 : S (n + 1) * (1 / D (n + 1) - 1 / D n) ≤ D (n + 1) * (1 / D (n + 1) - 1 / D n) :=
      mul_le_mul_of_nonneg_right hs1 hinv
    have h2 : D (n + 1) * (1 / D (n + 1) - 1 / D n) = 1 - D (n + 1) / D n := by
      field_simp
    have h3 : S (n + 1) * (1 / D (n + 1) - 1 / D n) = S (n + 1) / D (n + 1) - S (n + 1) / D n := by
      ring
    simp only [hΨ]
    rw [hsplit, add_div]
    linarith
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub'] at hsum
  have hSN : S N = 0 := by simp only [hSdef, Finset.Ico_self, Finset.sum_empty]
  have hS0 : S 0 / D 0 ≤ 1 := by
    rw [div_le_one (hD 0)]; exact hS 0 hN
  have : Ψ 0 - Ψ N = S 0 / D 0 + Real.log (D 0 / D (N - 1)) := by
    simp only [hΨ, hSN, zero_div, zero_add, hDN]
    rw [Real.log_div (hD 0).ne' (hD _).ne']; ring
  linarith

end L17aux

open ProportionalGroupDivision.Main in
theorem solution (N m : ℕ) (A : Matrix (Fin N) (Fin m) ℝ) (Δ : Fin N → ℝ)
    (hA : IsStructured A Δ) (r : ℝ) (hr : 1 ≤ r)
    (hratio : ∀ hN : 0 < N, Δ ⟨0, hN⟩ / Δ ⟨N - 1, by omega⟩ ≤ r) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter
        (fun i : Fin N => 2 * t * (Real.logb 2 r + 2) * Δ i ≤ ∑ g, |A i g|)).card : ℝ) ≤
      (m : ℝ) / t := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hpos, hanti, hent, hstr⟩ := hA
  set L := Real.logb 2 r + 2 with hLdef
  have hlogb : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two hr
  have hL : 0 < L := by linarith
  have hlogr : Real.log r ≤ Real.logb 2 r := by
    rw [Real.logb]
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2' : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hr0 : 0 ≤ Real.log r := Real.log_nonneg hr
    rw [le_div_iff₀ h2]
    nlinarith
  -- per column bound
  have col : ∀ g : Fin m, ∑ i : Fin N, A i g / Δ i ≤ 1 + Real.log r := by
    intro g
    set a : ℕ → ℝ := fun n => if h : n < N then A ⟨n, h⟩ g else 0 with ha
    set D : ℕ → ℝ := fun n => if h : n < N then Δ ⟨n, h⟩ else Δ ⟨N - 1, by omega⟩ with hDd
    have hDpos : ∀ n, 0 < D n := by
      intro n; simp only [hDd]; split_ifs <;> exact hpos _
    have hmono : ∀ n, n < N → D (n + 1) ≤ D n := by
      intro n hn
      simp only [hDd, dif_pos hn]
      split_ifs with h
      · exact hanti (show (⟨n, hn⟩ : Fin N) ≤ ⟨n + 1, h⟩ from Fin.mk_le_mk.mpr (by omega))
      · have : n = N - 1 := by omega
        subst this; exact le_refl _
    have ha0 : ∀ n, 0 ≤ a n := by
      intro n; simp only [ha]; split_ifs
      · exact (hent _ _).1
      · exact le_refl _
    have hS : ∀ n, n < N → ∑ h ∈ Finset.Ico n N, a h ≤ D n := by
      intro n hn
      have key := hstr ⟨n, hn⟩ g
      have e1 : ∑ h ∈ Finset.univ.filter (fun h : Fin N => (⟨n, hn⟩ : Fin N) ≤ h), A h g =
          ∑ h ∈ Finset.Ico n N, a h := by
        rw [Finset.sum_filter]
        have e2 : ∀ h : Fin N, (if (⟨n, hn⟩ : Fin N) ≤ h then A h g else 0) =
            (fun k : ℕ => if n ≤ k then a k else 0) (h : ℕ) := by
          intro h
          simp only [ha, dif_pos h.isLt, Fin.mk_le_mk, Fin.le_def]
        rw [Finset.sum_congr rfl (fun h _ => e2 h), Fin.sum_univ_eq_sum_range
          (fun k : ℕ => if n ≤ k then a k else 0) N, ← Finset.sum_filter]
        congr 1
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← e1]
      simp only [hDd, dif_pos hn]
      exact key
    have hDN : D N = D (N - 1) := by
      simp only [hDd, lt_irrefl, dif_neg (lt_irrefl N), show N - 1 < N by omega, dif_pos]
    have hb := L17aux.col_bound N hN a D hDpos hmono ha0 hS hDN
    have e3 : ∑ i : Fin N, A i g / Δ i = ∑ n ∈ Finset.range N, a n / D n := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => a n / D n) N]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ha, hDd, dif_pos i.isLt]
    rw [e3]
    have hratio' := hratio hN
    have e4 : D 0 / D (N - 1) = Δ ⟨0, hN⟩ / Δ ⟨N - 1, by omega⟩ := by
      simp only [hDd, dif_pos hN, dif_pos (show N - 1 < N by omega)]
    have hpos' : 0 < D 0 / D (N - 1) := div_pos (hDpos 0) (hDpos _)
    have : Real.log (D 0 / D (N - 1)) ≤ Real.log r := by
      apply Real.log_le_log hpos'
      rw [e4]; exact hratio'
    linarith
  -- counting
  set H := Finset.univ.filter (fun i : Fin N => 2 * t * L * Δ i ≤ ∑ g, |A i g|) with hH
  have habs : ∀ i g, |A i g| = A i g := fun i g => abs_of_nonneg (hent i g).1
  have hcard : (H.card : ℝ) ≤ ∑ i ∈ H, (∑ g, A i g) / (2 * t * L * Δ i) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [hH, Finset.mem_filter] at hi
    have hden : 0 < 2 * t * L * Δ i := by have := hpos i; positivity
    rw [Nat.cast_one, le_div_iff₀ hden, one_mul]
    simpa [habs] using hi.2
  have hsub : ∑ i ∈ H, (∑ g, A i g) / (2 * t * L * Δ i) ≤
      ∑ i, (∑ g, A i g) / (2 * t * L * Δ i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    have hden : 0 < 2 * t * L * Δ i := by have := hpos i; positivity
    apply div_nonneg _ hden.le
    exact Finset.sum_nonneg (fun g _ => (hent i g).1)
  have hre : ∑ i, (∑ g, A i g) / (2 * t * L * Δ i) =
      (1 / (2 * t * L)) * ∑ g, ∑ i, A i g / Δ i := by
    have e : ∀ i, (∑ g, A i g) / (2 * t * L * Δ i) = ∑ g, (1 / (2 * t * L)) * (A i g / Δ i) := by
      intro i
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro g _
      have := hpos i
      field_simp
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hcol : ∑ g : Fin m, ∑ i, A i g / Δ i ≤ m * (1 + Real.log r) := by
    calc ∑ g : Fin m, ∑ i, A i g / Δ i ≤ ∑ g : Fin m, (1 + Real.log r) :=
          Finset.sum_le_sum (fun g _ => col g)
      _ = m * (1 + Real.log r) := by simp; ring
  have hfin : (1 / (2 * t * L)) * (m * (1 + Real.log r)) ≤ m / t := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) ht]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h0 : 1 + Real.log r ≤ 2 * L := by rw [hLdef]; linarith
    have h1 := mul_le_mul_of_nonneg_left h0 hm
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    linarith [show (m : ℝ) * (2 * L) * t = m * (2 * t * L) by ring]
  have hmul : (1 / (2 * t * L)) * ∑ g, ∑ i, A i g / Δ i ≤ (1 / (2 * t * L)) * (m * (1 + Real.log r)) :=
    mul_le_mul_of_nonneg_left hcol (by positivity)
  linarith
