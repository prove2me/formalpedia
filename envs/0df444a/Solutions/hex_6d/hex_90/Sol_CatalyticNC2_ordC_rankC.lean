-- Prove2me | solution 1 for CatalyticNC2.ordC_rankC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:40.064769+00:00
-- url     : https://prove2.me/submissions/0c9e88e6-4120-4258-9e1c-0d1a9d96cb00

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Theorems.hex_4f.hex_77.Thm_CatalyticNC2_splitC_spec
open CatalyticNC2

namespace CatalyticNC2.Sol_ordC_rankC

/-! ### Rank -/

theorem rk_lt_rk {D : Finset ℕ} {x y : ℕ} (hx : x ∈ D) (hxy : x < y) :
    rankIn D x < rankIn D y := by
  unfold rankIn
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  · have := h (Finset.mem_filter.2 ⟨hx, hxy⟩)
    rw [Finset.mem_filter] at this; omega

theorem rk_le_card (D : Finset ℕ) (x : ℕ) : rankIn D x ≤ D.card := Finset.card_filter_le _ _

theorem rk_lt_card {D : Finset ℕ} {x : ℕ} (hx : x ∈ D) : rankIn D x < D.card :=
  lt_of_lt_of_le (rk_lt_rk hx (Nat.lt_succ_self x)) (rk_le_card D (x + 1))

theorem rk_inj {D : Finset ℕ} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (h : rankIn D x = rankIn D y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := rk_lt_rk hx hlt; omega
  · exact heq
  · have := rk_lt_rk hy hgt; omega

/-! ### The split listing -/

/-- Complement of the block `[p, r)` in `X`. -/
def Dc (X : Finset ℕ) (p r : ℕ) : Finset ℕ := X \ Finset.Ico p r

theorem mem_Dc {X : Finset ℕ} {p r x : ℕ} : x ∈ Dc X p r ↔ x ∈ X ∧ ¬ (p ≤ x ∧ x < r) := by
  unfold Dc; rw [Finset.mem_sdiff, Finset.mem_Ico]

theorem card_eq {X : Finset ℕ} {p r : ℕ} (hC : Finset.Ico p r ⊆ X) :
    X.card = (r - p) + (Dc X p r).card := by
  have := Finset.card_sdiff_add_card_eq_card hC
  rw [Nat.card_Ico] at this
  unfold Dc; omega

/-- Position function of the listing `[p,q)`, then `X \ [p,r)` sorted, then `[q,r)`. -/
def idx (X : Finset ℕ) (p q r : ℕ) (x : ℕ) : ℕ :=
  if p ≤ x ∧ x < r then
    (if x < q then x - p else (q - p) + (Dc X p r).card + (x - q))
  else (q - p) + rankIn (Dc X p r) x

theorem idx_D {X : Finset ℕ} {p q r x : ℕ} (hx : x ∈ Dc X p r) :
    idx X p q r x = (q - p) + rankIn (Dc X p r) x := by
  unfold idx; rw [if_neg (mem_Dc.1 hx).2]

theorem idx_C1 {X : Finset ℕ} {p q r x : ℕ} (h1 : p ≤ x) (h2 : x < q) (h3 : x < r) :
    idx X p q r x = x - p := by
  unfold idx; rw [if_pos ⟨h1, h3⟩, if_pos h2]

theorem idx_C2 {X : Finset ℕ} {p q r x : ℕ} (h1 : p ≤ x) (h2 : q ≤ x) (h3 : x < r) :
    idx X p q r x = (q - p) + (Dc X p r).card + (x - q) := by
  unfold idx; rw [if_pos ⟨h1, h3⟩, if_neg (by omega)]

theorem idx_spec (X : Finset ℕ) (p q r : ℕ) {x : ℕ} (hx : x ∈ X) :
    (p ≤ x ∧ x < r ∧ x < q ∧ idx X p q r x = x - p) ∨
    (p ≤ x ∧ x < r ∧ q ≤ x ∧
      idx X p q r x = (q - p) + (Dc X p r).card + (x - q)) ∨
    ((x < p ∨ r ≤ x) ∧ x ∈ Dc X p r ∧
      idx X p q r x = (q - p) + rankIn (Dc X p r) x ∧
      rankIn (Dc X p r) x < (Dc X p r).card) := by
  by_cases h : p ≤ x ∧ x < r
  · by_cases h2 : x < q
    · exact Or.inl ⟨h.1, h.2, h2, idx_C1 h.1 h2 h.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2, by omega, idx_C2 h.1 (by omega) h.2⟩)
  · have hxD : x ∈ Dc X p r := mem_Dc.2 ⟨hx, h⟩
    exact Or.inr (Or.inr ⟨by omega, hxD, idx_D hxD, rk_lt_card hxD⟩)

theorem idx_lt {X : Finset ℕ} {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hC : Finset.Ico p r ⊆ X) {x : ℕ} (hx : x ∈ X) : idx X p q r x < X.card := by
  have _ := hpq
  have hc := card_eq hC
  rcases idx_spec X p q r hx with h | h | h <;> omega

theorem idx_inj {X : Finset ℕ} {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) {x y : ℕ}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : idx X p q r x = idx X p q r y) : x = y := by
  have _ := hqr
  rcases idx_spec X p q r hx with h | h | h <;> rcases idx_spec X p q r hy with h' | h' | h'
  all_goals first | omega | exact rk_inj h.2.1 h'.2.1 (by omega)

theorem splitRank_eq (S : Finset ℕ) (x : ℕ) :
    splitRank S x = idx S (splitP S) (splitQ S) (splitR S) x := by
  unfold splitRank idx Dc splitD splitQ
  simp only [Nat.add_sub_cancel_left]

/-! ### `rankN` numbers the elements of `S` injectively below `|S|` -/

theorem split_facts (S : Finset ℕ) (h : useSplit S) :
    splitP S ≤ splitQ S ∧ splitQ S ≤ splitR S ∧
      Finset.Ico (splitP S) (splitR S) ⊆ S := by
  obtain ⟨h1, h2, -⟩ := splitC_spec S h
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · unfold splitQ; omega
  · unfold splitQ splitN1; omega
  · rw [Finset.mem_Ico] at hy; exact h2 y hy.1 hy.2

theorem rankN_split (S : Finset ℕ) (h : useSplit S) (x : ℕ) :
    rankN S x = idx S (splitP S) (splitQ S) (splitR S) x := by
  unfold rankN; rw [if_pos h, splitRank_eq]

theorem rankN_sorted (S : Finset ℕ) (h : ¬ useSplit S) (x : ℕ) : rankN S x = rankIn S x := by
  unfold rankN; rw [if_neg h]

theorem rankN_lt (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) : rankN S x < S.card := by
  by_cases h : useSplit S
  · obtain ⟨hpq, hqr, hC⟩ := split_facts S h
    rw [rankN_split S h]
    exact idx_lt hpq hqr hC hx
  · rw [rankN_sorted S h]; exact rk_lt_card hx

theorem rankN_inj (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : rankN S x = rankN S y) : x = y := by
  by_cases h : useSplit S
  · obtain ⟨hpq, hqr, hC⟩ := split_facts S h
    rw [rankN_split S h, rankN_split S h] at hxy
    exact idx_inj hpq hqr hx hy hxy
  · rw [rankN_sorted S h, rankN_sorted S h] at hxy; exact rk_inj hx hy hxy

theorem rankC_lt {w : ℕ} (X : Finset (Fin w)) {x : Fin w} (hx : x ∈ X) :
    rankC X x < X.card := by
  have := rankN_lt (X.map Fin.valEmbedding) (Finset.mem_map_of_mem Fin.valEmbedding hx)
  rwa [Finset.card_map] at this

theorem rankC_inj {w : ℕ} (X : Finset (Fin w)) {x y : Fin w} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : rankC X x = rankC X y) : x = y :=
  Fin.ext (rankN_inj (X.map Fin.valEmbedding) (Finset.mem_map_of_mem Fin.valEmbedding hx)
    (Finset.mem_map_of_mem Fin.valEmbedding hy) hxy)

theorem ordC_rankC' {w : ℕ} (hw : 0 < w) (X : Finset (Fin w)) {x : Fin w} (hx : x ∈ X) :
    ordC w hw X (rankC X x) = x := by
  have hne : (X.filter fun y => rankC X y = rankC X x).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  unfold ordC
  rw [dif_pos hne]
  have := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at this
  exact rankC_inj X this.1 hx this.2

end CatalyticNC2.Sol_ordC_rankC

open CatalyticNC2.Sol_ordC_rankC in
theorem solution (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (x : Fin w) (hx : x ∈ X) :
    rankC X x < X.card ∧ ordC w hw X (rankC X x) = x ∧
      ∀ y ∈ X, rankC X x = rankC X y → x = y :=
  have _ := hX
  ⟨rankC_lt X hx, ordC_rankC' hw X hx, fun _ hy h => rankC_inj X hx hy h⟩
