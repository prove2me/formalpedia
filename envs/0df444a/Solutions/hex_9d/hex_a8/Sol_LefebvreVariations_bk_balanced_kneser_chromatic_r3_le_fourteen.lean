-- Prove2me | solution 1 for LefebvreVariations.bk_balanced_kneser_chromatic_r3_le_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:08:46.863825+00:00
-- url     : https://prove2.me/submissions/d932cf2d-24da-4927-a029-cce4d132a421

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG

namespace BKR3

open BalancedKneser

/-- Fano lines `{k, k+1, k+3} mod 7`; index `k` and `k + 7` give the same line. -/
def L (k : Fin 14) : Finset (Fin 7) :=
  {⟨k.val % 7, by omega⟩, ⟨(k.val + 1) % 7, by omega⟩, ⟨(k.val + 3) % 7, by omega⟩}

/-- Colour `k < 7`: the trace contains line `L k`; colour `k ≥ 7`: the trace avoids `L k`. -/
def cond (S : Finset (Fin 7)) (k : Fin 14) : Bool :=
  if k.val < 7 then decide (L k ⊆ S) else decide (Disjoint S (L k))

def colF (S : Finset (Fin 7)) : Fin 14 := ((List.finRange 14).find? (cond S)).getD 0

/-- The Fano plane is not 2-colourable. -/
lemma spec : ∀ S : Finset (Fin 7), cond S (colF S) = true := by decide +kernel

lemma card_L : ∀ k : Fin 14, (L k).card = 3 := by decide +kernel

variable {N : ℕ} (h : 7 ≤ N)

/-- Trace of `A` on the first seven points. -/
def tr (A : Finset (Fin N)) : Finset (Fin 7) :=
  Finset.univ.filter fun i => Fin.castLE h i ∈ A

def M (T : Finset (Fin 7)) : Finset (Fin N) := T.map (Fin.castLEEmb h)

lemma M_sub {A : Finset (Fin N)} {T : Finset (Fin 7)} (hT : T ⊆ tr h A) : M h T ⊆ A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
  have := hT hi
  simpa [tr] using this

lemma M_disj {A : Finset (Fin N)} {T : Finset (Fin 7)} (hd : Disjoint (tr h A) T) :
    Disjoint A (M h T) := by
  rw [Finset.disjoint_left]
  intro x hxA hxM
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hxM
  exact Finset.disjoint_left.1 hd (by simpa [tr] using hxA) hi

lemma adj_ne (n : ℕ) (h : 7 ≤ 2 * n) (A B : KSet (2 * n) n) (hadj : (Gnr n 3).Adj A B) :
    colF (tr h A.1) ≠ colF (tr h B.1) := by
  intro heq
  obtain ⟨-, hlt⟩ := hadj
  have hA := spec (tr h A.1)
  have hB := spec (tr h B.1)
  rw [heq] at hA
  unfold cond at hA hB
  split_ifs at hA hB with hk
  · simp only [decide_eq_true_eq] at hA hB
    have := Finset.card_le_card (Finset.subset_inter (M_sub h hA) (M_sub h hB))
    rw [M, Finset.card_map, card_L] at this
    omega
  · simp only [decide_eq_true_eq] at hA hB
    have hU : A.1 ∪ B.1 ⊆ (M h (L (colF (tr h B.1))))ᶜ :=
      Finset.union_subset (Finset.subset_compl_iff_disjoint_right.2 (M_disj h hA))
        (Finset.subset_compl_iff_disjoint_right.2 (M_disj h hB))
    have h1 := Finset.card_le_card hU
    rw [Finset.card_compl, M, Finset.card_map, card_L] at h1
    have h2 := Finset.card_union_add_card_inter A.1 B.1
    rw [A.2, B.2] at h2
    simp only [Fintype.card_fin] at h1
    omega

end BKR3

open BalancedKneser in
theorem solution : ∀ n : ℕ, 4 ≤ n → (Gnr n 3).chromaticNumber ≤ 14 := by
  intro n hn
  have h : 7 ≤ 2 * n := by omega
  have hc : (Gnr n 3).Colorable 14 :=
    ⟨SimpleGraph.Coloring.mk (fun A => BKR3.colF (BKR3.tr h A.1))
      fun hadj => BKR3.adj_ne n h _ _ hadj⟩
  exact_mod_cast SimpleGraph.chromaticNumber_le_iff_colorable.2 hc
