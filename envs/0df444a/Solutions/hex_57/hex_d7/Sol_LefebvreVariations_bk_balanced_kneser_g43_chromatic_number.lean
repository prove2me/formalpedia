-- Prove2me | solution 1 for LefebvreVariations.bk_balanced_kneser_g43_chromatic_number
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:36:48.952564+00:00
-- url     : https://prove2.me/submissions/7f7eacc5-6dbb-46a3-9624-216d98f40011

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG

namespace BK43

open BalancedKneser

/-- Fano lines `{k, k+1, k+3} mod 7` on `{0,…,6}`; index `k` and `k + 7` give the same line. -/
def L (k : Fin 14) : Finset (Fin 8) :=
  {⟨k.val % 7, by omega⟩, ⟨(k.val + 1) % 7, by omega⟩, ⟨(k.val + 3) % 7, by omega⟩}

/-- Colour `k < 7`: the set contains line `L k`; colour `k ≥ 7`: the set avoids line `L k`. -/
def cond (A : Finset (Fin 8)) (k : Fin 14) : Bool :=
  if k.val < 7 then decide (L k ⊆ A) else decide (Disjoint A (L k))

def col (A : Finset (Fin 8)) : Fin 14 := ((List.finRange 14).find? (cond A)).getD 0

lemma spec : ∀ A : Finset (Fin 8), A.card = 4 → cond A (col A) = true := by decide +kernel

lemma card_L : ∀ k : Fin 14, (L k).card = 3 := by decide +kernel

def par (m : ℕ) : ℕ := (m % 2 + m / 2 % 2 + m / 4 % 2) % 2

/-- The 14 affine planes of `F_2^3` (points `0,…,7` as bit vectors): `{x | ⟨x, n⟩ = c}`. -/
def P (i : Fin 14) : Finset (Fin 8) :=
  Finset.univ.filter fun x : Fin 8 => par (x.val &&& (i.val / 2 + 1)) = i.val % 2

lemma card_P : ∀ i : Fin 14, (P i).card = 4 := by decide +kernel

lemma P_adj : ∀ i j : Fin 14, i ≠ j → P i ≠ P j ∧ (P i ∩ P j).card < 3 := by decide +kernel

lemma adj_ne (A B : KSet 8 4) (h : (Gnr 4 3).Adj A B) : col A.1 ≠ col B.1 := by
  intro heq
  obtain ⟨-, hlt⟩ := h
  have hA := spec A.1 A.2
  have hB := spec B.1 B.2
  rw [heq] at hA
  unfold cond at hA hB
  split_ifs at hA hB with hk
  · simp only [decide_eq_true_eq] at hA hB
    have := Finset.card_le_card (Finset.subset_inter hA hB)
    rw [card_L] at this
    omega
  · simp only [decide_eq_true_eq] at hA hB
    have hU : A.1 ∪ B.1 ⊆ (L (col B.1))ᶜ :=
      Finset.union_subset (Finset.subset_compl_iff_disjoint_right.2 hA)
        (Finset.subset_compl_iff_disjoint_right.2 hB)
    have h1 := Finset.card_le_card hU
    rw [Finset.card_compl, card_L] at h1
    have h2 := Finset.card_union_add_card_inter A.1 B.1
    rw [A.2, B.2] at h2
    simp only [Fintype.card_fin] at h1
    omega

end BK43

open BalancedKneser in
theorem solution : (Gnr 4 3).chromaticNumber = 14 := by
  apply le_antisymm
  · have hc : (Gnr 4 3).Colorable 14 :=
      ⟨SimpleGraph.Coloring.mk (fun A => BK43.col A.1) fun h => BK43.adj_ne _ _ h⟩
    exact_mod_cast SimpleGraph.chromaticNumber_le_iff_colorable.2 hc
  · have := SimpleGraph.le_chromaticNumber_of_pairwise_adj (G := Gnr 4 3) (n := 14)
      (by simp) (fun i : Fin 14 => (⟨BK43.P i, BK43.card_P i⟩ : KSet 8 4))
      (fun i j hij => ⟨fun h => (BK43.P_adj i j hij).1 (congrArg Subtype.val h),
        (BK43.P_adj i j hij).2⟩)
    exact_mod_cast this
