-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.quotient_even_content_multisets
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:04:11.724889+00:00
-- url     : https://prove2.me/submissions/bd021ffb-9f87-4ffa-ade1-825500bb0d66

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section
open scoped BigOperators
open QAlgorithms.Papers.Independent.Extend50.P34

namespace EvenContentQuotient

private def beads (μ : YoungDiagram) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => μ.rowLen i + n - 1 - i

private def runner (s : List ℕ) (b : ℕ) : List ℕ :=
  (s.filter fun x => x % 2 = b).map fun x => x / 2

private def unpack (s : List ℕ) : List ℕ :=
  s.zipIdx.map fun (x, i) => x - (s.length - 1 - i)

private lemma beads_desc (μ : YoungDiagram) (n : ℕ) :
    (beads μ n).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [beads, List.length_map, List.length_range] at hi hj
  simp only [beads, List.getElem_map, List.getElem_range]
  have h := μ.rowLen_anti i j hij.le
  omega

private lemma runner_desc {s : List ℕ} (hs : s.Pairwise (· > ·)) (b : ℕ) :
    (runner s b).Pairwise (· > ·) := by
  unfold runner
  rw [List.pairwise_map, List.pairwise_filter]
  refine hs.imp ?_
  intro a c hac ha hc
  simp only [decide_eq_true_eq] at ha hc
  omega

private lemma unpack_get (s : List ℕ) (i : ℕ) (hi : i < (unpack s).length) :
    (unpack s)[i] = s[i]'(by simpa [unpack] using hi) - (s.length - 1 - i) := by
  simp [unpack, List.getElem_zipIdx]

private lemma desc_gap {s : List ℕ} (hs : s.Pairwise (· > ·)) (i j : ℕ)
    (hj : j < s.length) (hij : i ≤ j) :
    s[j] + j ≤ s[i]'(hij.trans_lt hj) + i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst i; rfl
    · have hij' : i ≤ j := by omega
      have hj' : j < s.length := by omega
      have hstep := List.pairwise_iff_getElem.mp hs j (j + 1) hj' hj (by omega)
      have hprevious := ih hj' hij'
      omega

private lemma desc_offset_le {s : List ℕ} (hs : s.Pairwise (· > ·)) {i : ℕ}
    (hi : i < s.length) : s.length - 1 - i ≤ s[i] := by
  have hj : s.length - 1 < s.length := by omega
  have h := desc_gap hs i (s.length - 1) hj (by omega)
  omega

private lemma unpack_sorted {s : List ℕ} (hs : s.Pairwise (· > ·)) :
    (unpack s).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < s.length := by simpa [unpack] using hj
  have h := desc_gap hs i j hj' hij.le
  rw [unpack_get s i hi, unpack_get s j hj]
  omega

private lemma ofRowLens_height {w : List ℕ} (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).colLen 0 ≤ w.length := by
  by_contra! h
  have hc := YoungDiagram.mem_iff_lt_colLen.mpr h
  exact (Nat.lt_irrefl _) (YoungDiagram.mem_ofRowLens.mp hc).choose

private lemma beads_of_unpack {s : List ℕ} (hs : s.Pairwise (· > ·)) :
    beads (YoungDiagram.ofRowLens (unpack s) (unpack_sorted hs)) s.length = s := by
  have hlen : (unpack s).length = s.length := by simp [unpack]
  apply List.ext_getElem (by simp [beads])
  intro i hi hi'
  have hui : i < (unpack s).length := hlen ▸ hi'
  simp only [beads, List.getElem_map, List.getElem_range]
  have hrow := YoungDiagram.rowLen_ofRowLens (w := unpack s) (hw := unpack_sorted hs) ⟨i, hui⟩
  change (YoungDiagram.ofRowLens (unpack s) (unpack_sorted hs)).rowLen i = (unpack s)[i] at hrow
  rw [hrow, unpack_get s i hui]
  have h := desc_offset_le hs hi'
  omega

private lemma twoQuotient_unpack (μ : YoungDiagram) (b : Fin 2) :
    twoQuotient μ b =
      YoungDiagram.ofRowLens (unpack (runner (beads μ (2 * μ.colLen 0)) b))
        (unpack_sorted (runner_desc (beads_desc μ _) b)) := by
  unfold twoQuotient quotientRunner
  change YoungDiagram.ofRowLens
    ((unpack ((runner (beads μ (2 * μ.colLen 0)) b).mergeSort (· ≥ ·))).mergeSort (· ≥ ·)) _ = _
  have hs := runner_desc (beads_desc μ (2 * μ.colLen 0)) (b : ℕ)
  have h₁ := List.mergeSort_eq_self (· ≥ ·) (hs.imp fun h => h.le)
  have h₂ := List.mergeSort_eq_self (· ≥ ·) (List.sortedGE_iff_pairwise.mp (unpack_sorted hs))
  apply YoungDiagram.ext
  simp only [YoungDiagram.ofRowLens, h₁, h₂]

/-- The boundary sum over a diagram telescopes along each of its rows. -/
private lemma sum_content_difference (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n)
    (f : ℤ → ℤ) :
    (∑ c ∈ μ.cells, (f (content c) - f (content c - 1))) =
      (∑ i ∈ Finset.range n, (f ((μ.rowLen i : ℤ) - 1 - i) - f (-1 - i))) := by
  have hrows : ∀ c ∈ μ.cells, c.1 ∈ Finset.range n := by
    rintro ⟨i, j⟩ hc
    rw [Finset.mem_range]
    exact (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j)
      ((YoungDiagram.mem_cells _).mp hc))).trans_le hn
  rw [← Finset.sum_fiberwise_of_maps_to hrows]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ c ∈ μ.row i, (f (content c) - f (content c - 1))) = _
  rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  simp only [content]
  generalize μ.rowLen i = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring_nf

private def beadSum (f : ℤ → ℤ) (n : ℕ) (s : List ℕ) : ℤ :=
  (s.map fun (x : ℕ) => f ((x : ℤ) - n)).sum

private def emptySum (f : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, f (-1 - i)

private lemma sum_content_beads (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n)
    (f : ℤ → ℤ) :
    (∑ c ∈ μ.cells, (f (content c) - f (content c - 1))) =
      beadSum f n (beads μ n) - emptySum f n := by
  rw [sum_content_difference μ n hn, Finset.sum_sub_distrib, emptySum]
  congr 1
  have hsum : beadSum f n (beads μ n) =
      ∑ i ∈ Finset.range n, f (((μ.rowLen i + n - 1 - i : ℕ) : ℤ) - n) := by
    simp only [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe, beadSum, beads, List.map_map, Function.comp_def]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  have hii := Finset.mem_range.mp hi
  congr 1
  omega

private def evenMark (k : ℤ) : ℤ := if k % 2 = 0 then 1 else 0

private def charge (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, (evenMark (content c) - evenMark (content c - 1))

private lemma evenMark_period (k : ℤ) : evenMark (k + 2) = evenMark k := by
  unfold evenMark
  have h : (k + 2) % 2 = k % 2 := by omega
  rw [h]

private lemma charge_domino {μ ν : YoungDiagram} (h : RemovesDomino μ ν) :
    charge μ = charge ν := by
  obtain ⟨hsub, a, b, hne, hd, hadj⟩ := h
  have hc : content a = content b + 1 ∨ content b = content a + 1 := by
    unfold content
    rcases hadj with ⟨ha, hb | hb⟩ | ⟨ha, hb | hb⟩ <;> omega
  have hzero : (evenMark (content a) - evenMark (content a - 1)) +
      (evenMark (content b) - evenMark (content b - 1)) = 0 := by
    rcases hc with h | h
    · rw [h, add_sub_cancel_right]
      have hp := evenMark_period (content b - 1)
      rw [show content b - 1 + 2 = content b + 1 by omega] at hp
      omega
    · rw [h, add_sub_cancel_right]
      have hp := evenMark_period (content a - 1)
      rw [show content a - 1 + 2 = content a + 1 by omega] at hp
      omega
  have hsum := Finset.sum_sdiff (f := fun c =>
    evenMark (content c) - evenMark (content c - 1)) hsub
  rw [hd, Finset.sum_pair hne, hzero, zero_add] at hsum
  exact hsum.symm

private lemma charge_balanced {μ : YoungDiagram} (h : DominoBalanced μ) : charge μ = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp [charge, YoungDiagram.cells_bot]
  | head hstep _ ih => exact (charge_domino hstep).trans ih

private lemma emptySum_evenMark (h : ℕ) : emptySum evenMark (2 * h) = h := by
  induction h with
  | zero => simp [emptySum]
  | succ h ih =>
    unfold emptySum at ih ⊢
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h₀ : (-1 - ((2 * h : ℕ) : ℤ)) % 2 ≠ 0 := by omega
    have h₁ : (-1 - ((2 * h + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
    unfold evenMark
    rw [if_neg h₀, if_pos h₁]
    omega

private lemma beadSum_evenMark (h : ℕ) (s : List ℕ) :
    beadSum evenMark (2 * h) s = (runner s 0).length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change evenMark ((x : ℤ) - ((2 * h : ℕ) : ℤ)) + beadSum evenMark (2 * h) s = _
    rw [ih]
    by_cases hx : x % 2 = 0
    · have hx' : ((x : ℤ) - ((2 * h : ℕ) : ℤ)) % 2 = 0 := by omega
      rw [evenMark, if_pos hx']
      simp [runner, hx, add_comm]
    · have hx' : ((x : ℤ) - ((2 * h : ℕ) : ℤ)) % 2 ≠ 0 := by omega
      rw [evenMark, if_neg hx']
      simp [runner, hx]

private lemma runner_length_add (s : List ℕ) :
    (runner s 0).length + (runner s 1).length = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rw [List.length_cons, ← ih]
    rcases hx with h | h <;> simp [runner, h] <;> omega

private lemma runner_lengths (μ : YoungDiagram) (hμ : DominoBalanced μ) (h : ℕ)
    (hh : μ.colLen 0 ≤ 2 * h) :
    (runner (beads μ (2 * h)) 0).length = h ∧
      (runner (beads μ (2 * h)) 1).length = h := by
  have hz := charge_balanced hμ
  unfold charge at hz
  rw [sum_content_beads μ (2 * h) hh, beadSum_evenMark, emptySum_evenMark] at hz
  have ht := runner_length_add (beads μ (2 * h))
  have htotal : (beads μ (2 * h)).length = 2 * h := by simp [beads]
  omega

private def atLeast (k z : ℤ) : ℤ := if k ≤ z then 1 else 0

private def diagonal (μ : YoungDiagram) (k : ℤ) : ℤ :=
  (μ.cells.filter fun c => k = content c).card

private lemma diagonal_beads (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n) (k : ℤ) :
    diagonal μ k = beadSum (atLeast k) n (beads μ n) - emptySum (atLeast k) n := by
  rw [← sum_content_beads μ n hn, diagonal, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro c _
  unfold atLeast
  split_ifs <;> omega

private lemma runner_cons (x : ℕ) (s : List ℕ) (b : ℕ) :
    runner (x :: s) b = if x % 2 = b then x / 2 :: runner s b else runner s b := by
  by_cases h : x % 2 = b <;> simp [runner, h]

private lemma beadSum_cons (f : ℤ → ℤ) (n x : ℕ) (s : List ℕ) :
    beadSum f n (x :: s) = f ((x : ℤ) - n) + beadSum f n s := rfl

private lemma beadSum_split (h : ℕ) (k : ℤ) (s : List ℕ) :
    beadSum (atLeast (2 * k)) (2 * h) s =
      beadSum (atLeast k) h (runner s 0) + beadSum (atLeast k) h (runner s 1) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hcompare : 2 * k ≤ (x : ℤ) - ((2 * h : ℕ) : ℤ) ↔
        k ≤ ((x / 2 : ℕ) : ℤ) - h := by omega
    have hmark : atLeast (2 * k) ((x : ℤ) - ((2 * h : ℕ) : ℤ)) =
        atLeast k (((x / 2 : ℕ) : ℤ) - h) := by simp only [atLeast, hcompare]
    rw [beadSum_cons, ih, hmark, runner_cons x s 0, runner_cons x s 1]
    rcases hx with h₀ | h₁
    · rw [if_pos h₀, if_neg (h₀.trans_ne (by decide)), beadSum_cons]
      abel
    · rw [if_neg (h₁.trans_ne (by decide)), if_pos h₁, beadSum_cons]
      abel

private lemma emptySum_split (h : ℕ) (k : ℤ) :
    emptySum (atLeast (2 * k)) (2 * h) = 2 * emptySum (atLeast k) h := by
  induction h with
  | zero => simp [emptySum]
  | succ h ih =>
    unfold emptySum at ih ⊢
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h₀ : 2 * k ≤ -1 - ((2 * h : ℕ) : ℤ) ↔ k ≤ -1 - (h : ℤ) := by omega
    have h₁ : 2 * k ≤ -1 - ((2 * h + 1 : ℕ) : ℤ) ↔ k ≤ -1 - (h : ℤ) := by omega
    simp only [atLeast, h₀, h₁]
    ring

private lemma quotient_diagonal (μ : YoungDiagram) (hμ : DominoBalanced μ) (k : ℤ) :
    diagonal (twoQuotient μ 0) k + diagonal (twoQuotient μ 1) k = diagonal μ (2 * k) := by
  let h := μ.colLen 0
  let s := beads μ (2 * h)
  have hh : μ.colLen 0 ≤ 2 * h := by dsimp [h]; omega
  have hl := runner_lengths μ hμ h hh
  have hq (b : Fin 2) (hb : (runner s b).length = h) :
      diagonal (twoQuotient μ b) k = beadSum (atLeast k) h (runner s b) - emptySum (atLeast k) h := by
    rw [twoQuotient_unpack]
    change diagonal (YoungDiagram.ofRowLens (unpack (runner s b)) _) k = _
    have hheight := ofRowLens_height (unpack_sorted (runner_desc (beads_desc μ (2 * h)) b))
    have hheight' : (YoungDiagram.ofRowLens (unpack (runner s b))
        (unpack_sorted (runner_desc (beads_desc μ (2 * h)) b))).colLen 0 ≤ h := by
      calc
        _ ≤ (unpack (runner s b)).length := hheight
        _ = (runner s b).length := by simp [unpack]
        _ = h := hb
    rw [diagonal_beads _ h hheight']
    have hb' := beads_of_unpack (runner_desc (beads_desc μ (2 * h)) b)
    change beads (YoungDiagram.ofRowLens (unpack (runner s b)) _) (runner s b).length =
      runner s b at hb'
    rw [hb] at hb'
    rw [hb']
  rw [hq 0 hl.1, hq 1 hl.2, diagonal_beads μ (2 * h) hh, beadSum_split, emptySum_split]
  change beadSum (atLeast k) h (runner s 0) - emptySum (atLeast k) h +
    (beadSum (atLeast k) h (runner s 1) - emptySum (atLeast k) h) = _
  ring

private lemma count_content (μ : YoungDiagram) (k : ℤ) :
    ((μ.cells.val.map content).count k : ℤ) = diagonal μ k := by
  rw [Multiset.count_map, ← Finset.filter_val]
  rfl

private lemma count_even_content (μ : YoungDiagram) (k : ℤ) :
    (((parityCells μ true).val.map (fun c => content c / 2)).count k : ℤ) = diagonal μ (2 * k) := by
  classical
  simp only [Multiset.count_map, ← Finset.filter_val, diagonal]
  have heq : ((parityCells μ true).filter fun c => k = content c / 2) =
      μ.cells.filter (fun c => 2 * k = content c) := by
    ext c
    simp only [parityCells, Finset.mem_filter, if_true, Int.even_iff]
    constructor
    · rintro ⟨⟨hc, he⟩, hk⟩
      exact ⟨hc, by omega⟩
    · rintro ⟨hc, hk⟩
      exact ⟨⟨hc, by omega⟩, by omega⟩
  rw [heq]
  rfl

end EvenContentQuotient

/-- The multiplicity of each quotient content is the multiplicity of twice that
content in the balanced diagram. -/
theorem solution (mu : YoungDiagram) (hmu : DominoBalanced mu) :
    ((twoQuotient mu 0).cells.val.map content) +
      ((twoQuotient mu 1).cells.val.map content) =
        (parityCells mu true).val.map (fun c => content c / 2) := by
  apply Multiset.ext.mpr
  intro k
  apply Int.ofNat_inj.mp
  rw [Multiset.count_add, Nat.cast_add, EvenContentQuotient.count_content,
    EvenContentQuotient.count_content, EvenContentQuotient.count_even_content]
  exact EvenContentQuotient.quotient_diagonal mu hmu k
