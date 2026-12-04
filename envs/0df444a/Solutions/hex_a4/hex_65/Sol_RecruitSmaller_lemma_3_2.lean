-- Prove2me | solution 1 for RecruitSmaller.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:03:53.586486+00:00
-- url     : https://prove2.me/submissions/efb348c0-45e8-4866-b347-aff172d6d3e9

import Mathlib
import Definitions.hex_ab.hex_77.Def_RecruitSmaller_buyerOrd
import Definitions.hex_f8.hex_81.Def_RecruitSmaller_sellerOrd
import Definitions.hex_0a.hex_cb.Def_RecruitSmaller_strEx

open RecruitSmaller

theorem rs32_buyerOrd_anti {m : ℕ} (b : Fin m → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ m) : buyerOrd b j ≤ buyerOrd b i := by
  unfold buyerOrd
  rw [dif_pos ⟨by omega, hj⟩, dif_pos ⟨hi, by omega⟩]
  exact Tuple.monotone_sort b (show (⟨m - j, by omega⟩ : Fin m) ≤ ⟨m - i, by omega⟩ by
    rw [Fin.mk_le_mk]; omega)

theorem rs32_sellerOrd_mono {k : ℕ} (s : Fin k → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ k) : sellerOrd s i ≤ sellerOrd s j := by
  unfold sellerOrd
  rw [dif_pos ⟨hi, by omega⟩, dif_pos ⟨by omega, hj⟩]
  exact Tuple.monotone_sort s (show (⟨i - 1, by omega⟩ : Fin k) ≤ ⟨j - 1, by omega⟩ by
    rw [Fin.mk_le_mk]; omega)

theorem solution (m n k : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hk : n + 1 ≤ k)
    (b : Fin m → ℝ) (s : Fin k → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, (RecruitSmaller.buyerOrd b i - RecruitSmaller.sellerOrd s i) *
        (if RecruitSmaller.sellerOrd s (i + 1) ≤ RecruitSmaller.buyerOrd b i then (1 : ℝ) else 0)
      ≤ RecruitSmaller.strEx b s := by
  set F := (Finset.Icc 1 (min m k)).filter (fun i => sellerOrd s i ≤ buyerOrd b i) with hF
  have hr : tradeSize b s = F.sup id := rfl
  have hrle : tradeSize b s ≤ min m k := by
    rw [hr]; apply Finset.sup_le; intro i hi
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hi; exact hi.1.2
  have htle : numTraded b s ≤ tradeSize b s := by
    unfold numTraded; split_ifs <;> omega
  -- every indicated rank is traded
  have hA : ∀ i, 1 ≤ i → i ≤ n → sellerOrd s (i + 1) ≤ buyerOrd b i → i ≤ numTraded b s := by
    intro i hi1 hin hle
    have hmem : i ∈ F := by
      simp only [hF, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hi1, by omega⟩, (rs32_sellerOrd_mono s hi1 (Nat.le_succ i) (by omega)).trans hle⟩
    have hir : i ≤ tradeSize b s := by rw [hr]; exact Finset.le_sup (f := id) hmem
    unfold numTraded
    rw [if_neg (by omega)]
    rcases Nat.lt_or_ge i (tradeSize b s) with h | h
    · split_ifs <;> omega
    · have heq : tradeSize b s = i := le_antisymm h hir
      rw [if_neg]
      · omega
      · rw [heq]; unfold sellerOrdExt
        rw [if_pos (by omega), WithTop.coe_lt_coe, not_lt]; exact hle
  -- traded terms are nonnegative
  have hB : ∀ j ∈ Finset.Icc 1 (numTraded b s), 0 ≤ buyerOrd b j - sellerOrd s j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hne : F.Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hr, hc] at htle; simp at htle; omega
    obtain ⟨r, hrF, hreq⟩ := Finset.exists_mem_eq_sup F hne id
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hrF
    have hjr : j ≤ r := by
      have := hr ▸ htle; simp only [id] at hreq; omega
    have h1 := rs32_sellerOrd_mono s hj.1 hjr (by omega)
    have h2 := rs32_buyerOrd_anti b hj.1 hjr (by omega)
    linarith [hrF.2]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold strEx
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    rw [Finset.mem_Icc]
    exact ⟨hi.1.1, hA i hi.1.1 hi.1.2 hi.2⟩
  · intro j hj _
    exact hB j hj
