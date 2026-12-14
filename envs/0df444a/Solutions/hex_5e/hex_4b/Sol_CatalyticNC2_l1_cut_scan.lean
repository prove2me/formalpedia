-- Prove2me | solution 1 for CatalyticNC2.l1_cut_scan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T11:06:22.807541+00:00
-- url     : https://prove2.me/submissions/78c6dcb7-3d28-466b-8d03-2e33e2607aa3

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg
import Theorems.hex_cc.hex_81.Thm_CatalyticNC2_endCuts_eq_filter
import Theorems.hex_9d.hex_bc.Thm_CatalyticNC2_mem_childArc_ordC
import Theorems.hex_6d.hex_90.Thm_CatalyticNC2_ordC_rankC
import Theorems.hex_6a.hex_d6.Thm_CatalyticNC2_rankC_ordC
import Theorems.hex_09.hex_15.Thm_CatalyticNC2_ordC_balanced
import Theorems.hex_4f.hex_77.Thm_CatalyticNC2_splitC_spec
import Theorems.hex_58.hex_e7.Thm_CatalyticNC2_splitC_unique
import Theorems.hex_30.hex_7a.Thm_CatalyticNC2_stateNum_facts

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

/-!
# The cut scan (`l1_cut_scan`)

The program makes two left-to-right scans over the cuts `c = 0, …, 2 ^ (b + 1) - 1`.

* The *pre-pass* walks through the end cuts of `X`, keeps the membership of the positions
  `c - 1` and `c` and the number of elements of `X` below `c`, and collects the data of the
  split listing (number of maximal intervals, the long interval, the first other right end).
* The *main scan* computes for every position its piece (`B`, the pivot, `B'` or none) from
  its rank in the concrete listing, and from the pieces of the two neighbours of a cut it
  appends the cut and its state to the codes of the two arcs, counts the junction cuts and
  records the pivot and its two states.

Layers: digit codes and lists; sets, junction cuts and ranks; the split data; a small command
language whose shift loops are primitives with an exact semantics; the phases of the two loop
bodies; the loop invariants; the assembly.
-/

namespace CatalyticNC2.SolCutScan

/-! ### Lists of cuts and digit codes -/

/-- Number of cuts below `c` that satisfy `p`. -/
def cnt (p : ℕ → Bool) (c : ℕ) : ℕ := ((List.range c).filter p).length

theorem filter_range_succ (p : ℕ → Bool) (c : ℕ) :
    (List.range (c + 1)).filter p = (List.range c).filter p ++ (if p c then [c] else []) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p c <;> simp [h]

theorem cnt_zero (p : ℕ → Bool) : cnt p 0 = 0 := by simp [cnt]

theorem cnt_succ (p : ℕ → Bool) (c : ℕ) : cnt p (c + 1) = cnt p c + (if p c then 1 else 0) := by
  unfold cnt
  rw [filter_range_succ]
  by_cases h : p c <;> simp [h]

theorem cnt_mono (p : ℕ → Bool) {c d : ℕ} (h : c ≤ d) : cnt p c ≤ cnt p d := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cnt_succ]; omega

/-- The code (base `B`, least significant digit first) of the digits `g c` for the cuts
`c` below the bound that satisfy `p`. -/
def acc (B : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (c : ℕ) : ℕ :=
  Nat.ofDigits B (((List.range c).filter p).map g)

theorem acc_zero (B : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) : acc B g p 0 = 0 := by simp [acc]

theorem acc_succ (B : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (c : ℕ) :
    acc B g p (c + 1) = if p c then acc B g p c + B ^ cnt p c * g c else acc B g p c := by
  unfold acc cnt
  rw [filter_range_succ]
  by_cases h : p c
  · simp [h, Nat.ofDigits_append]
  · simp [h]

theorem acc_lt (B : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (c : ℕ) (hB : 1 < B)
    (hg : ∀ i, i < c → g i < B) : acc B g p c < B ^ cnt p c := by
  unfold acc cnt
  have h := Nat.ofDigits_lt_base_pow_length (b := B) (l := ((List.range c).filter p).map g) hB
    (by
      intro d hd
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hd
      obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hd
      exact hg i hi)
  simpa using h

theorem ofDigits_div_mod (B : ℕ) (hB : 0 < B) : ∀ (l : List ℕ) (i : ℕ), (∀ d ∈ l, d < B) →
    Nat.ofDigits B l / B ^ i % B = l.getD i 0
  | [], i, _ => by simp
  | a :: l, 0, h => by
    have ha : a < B := h a (by simp)
    simp [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  | a :: l, i + 1, h => by
    have ha : a < B := h a (by simp)
    have ih := ofDigits_div_mod B hB l i (fun d hd => h d (by simp [hd]))
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt ha, Nat.zero_add]
    simpa using ih

theorem range_split {c n : ℕ} (h : c < n) :
    List.range n = List.range c ++ c :: List.range' (c + 1) (n - (c + 1)) := by
  have h1 : n = c + ((n - (c + 1)) + 1) := by omega
  conv_lhs => rw [h1]
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1, List.range'_succ]
  simp

theorem filter_range_split (p : ℕ → Bool) {c n : ℕ} (h : c < n) :
    (List.range n).filter p = (List.range c).filter p ++
      ((if p c then [c] else []) ++ (List.range' (c + 1) (n - (c + 1))).filter p) := by
  rw [range_split h, List.filter_append, List.filter_cons]
  by_cases hp : p c <;> simp [hp]

theorem getElem?_filter_range (p : ℕ → Bool) {c n : ℕ} (h : c < n) (hp : p c = true) :
    ((List.range n).filter p)[cnt p c]? = some c := by
  rw [filter_range_split p h, List.getElem?_append_right (by simp [cnt])]
  simp [cnt, hp]

theorem getElem?_filter_range_lt (p : ℕ → Bool) {c n : ℕ} (h : c < n) (hp : p c = false)
    (e : ℕ) (he : ((List.range n).filter p)[cnt p c]? = some e) : c < e := by
  rw [filter_range_split p h, List.getElem?_append_right (by simp [cnt])] at he
  simp only [cnt, hp, Nat.sub_self, Bool.false_eq_true, ↓reduceIte, List.nil_append] at he
  have hm := List.mem_of_getElem? he
  simp only [List.mem_filter, List.mem_range'_1] at hm
  omega

/-- Popping a digit of a stream of mapped digits. -/
theorem pop_digit (B : ℕ) (hB : 0 < B) (g : ℕ → ℕ) (p : ℕ → Bool) {c n : ℕ} (h : c < n)
    (hp : p c = true) (hg : ∀ i, i < n → g i < B) :
    Nat.ofDigits B (((List.range n).filter p).map g) / B ^ cnt p c % B = g c := by
  rw [ofDigits_div_mod B hB _ _ (by
    intro d hd
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hd
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hd
    exact hg i hi)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_filter_range p h hp]
  rfl

/-- Peeking at the stream of the cuts themselves. -/
theorem peek_digit (B : ℕ) (p : ℕ → Bool) {c n : ℕ} (h : c < n) (hn : n ≤ B)
    (hne : (List.range n).filter p ≠ []) :
    Nat.ofDigits B ((List.range n).filter p) / B ^ cnt p c % B = c ↔ p c = true := by
  have hB : 0 < B := by omega
  have hd : ∀ d ∈ (List.range n).filter p, d < B := by
    intro d hd
    simp only [List.mem_filter, List.mem_range] at hd
    omega
  constructor
  · intro heq
    by_contra hp
    have hp' : p c = false := by simpa using hp
    rw [ofDigits_div_mod B hB _ _ hd, List.getD_eq_getElem?_getD] at heq
    cases hget : ((List.range n).filter p)[cnt p c]? with
    | none =>
      rw [hget] at heq
      have hc0 : c = 0 := by simpa using heq.symm
      subst hc0
      rw [cnt_zero] at hget
      cases hl : (List.range n).filter p with
      | nil => exact hne hl
      | cons a l => rw [hl] at hget; simp at hget
    | some e =>
      rw [hget] at heq
      have := getElem?_filter_range_lt p h hp' e hget
      simp at heq
      omega
  · intro hp
    have := pop_digit B hB id p h hp (fun i hi => by simp; omega)
    simpa using this

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### Sets of positions as sets of numbers -/

/-- The set of the values of the positions in `X`. -/
def vs {n : ℕ} (X : Finset (Fin n)) : Finset ℕ := X.map Fin.valEmbedding

theorem mem_vs {n : ℕ} (X : Finset (Fin n)) (p : ℕ) :
    p ∈ vs X ↔ ∃ h : p < n, (⟨p, h⟩ : Fin n) ∈ X := by
  simp only [vs, Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩

theorem val_mem_vs {n : ℕ} (X : Finset (Fin n)) (x : Fin n) : x.val ∈ vs X ↔ x ∈ X := by
  rw [mem_vs]
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨x.isLt, hx⟩

theorem lt_of_mem_vs {n : ℕ} {X : Finset (Fin n)} {p : ℕ} (h : p ∈ vs X) : p < n := by
  rw [mem_vs] at h; exact h.1

theorem vs_card {n : ℕ} (X : Finset (Fin n)) : (vs X).card = X.card := by simp [vs]

/-- Indicator of a decidable proposition. -/
def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

/-- `c` is a boundary cut of `T`: exactly one of the positions `c - 1` and `c` is in `T`. -/
def bdy (T : Finset ℕ) (c : ℕ) : Bool := decide (c ≠ 0 ∧ c - 1 ∈ T) != decide (c ∈ T)

theorem endCuts_eq {n : ℕ} (X : Finset (Fin n)) :
    endCuts X = (List.range (n + 1)).filter (bdy (vs X)) := by
  rw [endCuts_eq_filter]
  apply List.filter_congr
  intro c _
  unfold bdy
  have h1 : (c ∈ X.image fun x => x.val + 1) ↔ (c ≠ 0 ∧ c - 1 ∈ vs X) := by
    simp only [Finset.mem_image, mem_vs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by omega, x.isLt, hx⟩
    · rintro ⟨h0, h, hx⟩
      exact ⟨_, hx, by simp; omega⟩
  have h2 : (c ∈ X.image fun x => x.val) ↔ c ∈ vs X := by
    simp only [Finset.mem_image, mem_vs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.isLt, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨_, hx, rfl⟩
  simp only [h1, h2]

/-- A union of at most `k` intervals has at most `2 k` boundary cuts. -/
theorem cnt_bdy_le' (k : ℕ) (T : Finset ℕ) (hT : IsUnionOfIntervals k T) (c : ℕ) :
    cnt (bdy T) c ≤ 2 * k := by
  obtain ⟨I, rfl⟩ := hT
  set T := Finset.univ.biUnion fun j => Finset.Ico (I j).1 (I j).2 with hTdef
  have hnd : ((List.range c).filter (bdy T)).Nodup := List.Nodup.filter _ List.nodup_range
  have hmem : ∀ y, y ∈ T ↔ ∃ j, (I j).1 ≤ y ∧ y < (I j).2 := by
    intro y; simp [hTdef]
  have hsub : ((List.range c).filter (bdy T)).toFinset ⊆
      (Finset.univ.image fun j => (I j).1) ∪ (Finset.univ.image fun j => (I j).2) := by
    intro d hd
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hd
    obtain ⟨-, hb⟩ := hd
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hd1 : d ∈ T
    · have hprev : ¬ (d ≠ 0 ∧ d - 1 ∈ T) := by
        intro hp
        simp [bdy, hd1, hp] at hb
      obtain ⟨j, hj1, hj2⟩ := (hmem d).1 hd1
      left
      refine ⟨j, ?_⟩
      by_contra hne
      have hu : (I j).1 ≤ d - 1 := by omega
      have hv : d - 1 < (I j).2 := by omega
      exact hprev ⟨by omega, (hmem _).2 ⟨j, hu, hv⟩⟩
    · have hprev : d ≠ 0 ∧ d - 1 ∈ T := by
        by_contra hp
        simp [bdy, hd1, hp] at hb
      obtain ⟨j, hj1, hj2⟩ := (hmem _).1 hprev.2
      right
      refine ⟨j, ?_⟩
      by_contra hne
      have h0 := hprev.1
      have hu : (I j).1 ≤ d := by omega
      have hv : d < (I j).2 := by omega
      exact hd1 ((hmem _).2 ⟨j, hu, hv⟩)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hcard
  have h1 : ((Finset.univ : Finset (Fin k)).image fun j => (I j).1).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have h2 : ((Finset.univ : Finset (Fin k)).image fun j => (I j).2).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have h3 := Finset.card_union_le ((Finset.univ : Finset (Fin k)).image fun j => (I j).1)
    ((Finset.univ : Finset (Fin k)).image fun j => (I j).2)
  unfold cnt
  omega

theorem cnt_bdy_le (T : Finset ℕ) (hT : IsUnionOfIntervals 64 T) (c : ℕ) :
    cnt (bdy T) c ≤ 128 := cnt_bdy_le' 64 T hT c

/-! ### Junction cuts -/

theorem mem_rightCuts {n : ℕ} (A : Finset (Fin n)) (c : Fin (n + 1)) :
    c ∈ rightCuts A ↔ c.val ≠ 0 ∧ c.val - 1 ∈ vs A := by
  simp only [rightCuts, Finset.mem_image, mem_vs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp, by simp, by simpa using hx⟩
  · rintro ⟨h0, h, hx⟩
    exact ⟨_, hx, by ext; simp; omega⟩

theorem mem_leftCuts {n : ℕ} (A : Finset (Fin n)) (c : Fin (n + 1)) :
    c ∈ leftCuts A ↔ c.val ∈ vs A := by
  simp only [leftCuts, Finset.mem_image, mem_vs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp, by simpa using hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, by ext; simp⟩

/-- `c` is a junction cut between two different pieces among `SB`, `{xv}`, `SB2`. -/
def isJ (SB SB2 : Finset ℕ) (xv : ℕ) (c : ℕ) : Bool :=
  decide (c ≠ 0 ∧ ((c - 1 ∈ SB ∧ c = xv) ∨ (c - 1 = xv ∧ c ∈ SB) ∨
    ((c - 1 ∈ SB ∨ c - 1 = xv) ∧ c ∈ SB2) ∨ (c - 1 ∈ SB2 ∧ (c ∈ SB ∨ c = xv))))

theorem mem_vs_union_singleton {n : ℕ} (A : Finset (Fin n)) (x : Fin n) (p : ℕ) :
    p ∈ vs (A ∪ {x}) ↔ p ∈ vs A ∨ p = x.val := by
  simp only [mem_vs, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact Or.inl ⟨h, h1⟩
    · right; rw [← h1]
  · rintro (⟨h, h1⟩ | h1)
    · exact ⟨h, Or.inl h1⟩
    · subst h1; exact ⟨x.isLt, Or.inr rfl⟩

theorem mem_vs_singleton {n : ℕ} (x : Fin n) (p : ℕ) : p ∈ vs ({x} : Finset (Fin n)) ↔ p = x.val := by
  simp only [mem_vs, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1⟩; rw [← h1]
  · rintro rfl; exact ⟨x.isLt, rfl⟩

theorem mem_J {n : ℕ} (A1 A2 : Finset (Fin n)) (x : Fin n) (c : Fin (n + 1)) :
    c ∈ junctionCuts A1 {x} ∪ junctionCuts (A1 ∪ {x}) A2 ↔
      isJ (vs A1) (vs A2) x.val c.val = true := by
  simp only [junctionCuts, Finset.mem_union, Finset.mem_inter, mem_rightCuts, mem_leftCuts,
    mem_vs_union_singleton, mem_vs_singleton, isJ, decide_eq_true_eq]
  tauto

theorem J_list {n : ℕ} (J : Finset (Fin (n + 1))) (pj : ℕ → Bool)
    (h : ∀ c : Fin (n + 1), c ∈ J ↔ pj c.val = true) :
    (J.sort (· ≤ ·)).map (fun c => c.val) = (List.range (n + 1)).filter pj := by
  apply List.SortedLT.eq_of_mem_iff
  · exact (Fin.val_strictMono.sortedLT_listMap).2 (Finset.sortedLT_sort J)
  · rw [List.sortedLT_iff_pairwise]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  · intro a
    simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.isLt, (h c).1 hc⟩
    · rintro ⟨ha, hp⟩
      exact ⟨⟨a, ha⟩, (h _).2 hp, rfl⟩

/-! ### Ranks -/

theorem rankIn_zero (S : Finset ℕ) : rankIn S 0 = 0 := by simp [rankIn]

theorem rankIn_succ (S : Finset ℕ) (c : ℕ) : rankIn S (c + 1) = rankIn S c + ind (c ∈ S) := by
  unfold rankIn ind
  by_cases h : c ∈ S
  · have : S.filter (fun y => y < c + 1) = insert c (S.filter fun y => y < c) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y = c
        · exact Or.inl hy
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp), if_pos h]
  · have : S.filter (fun y => y < c + 1) = S.filter fun y => y < c := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have : y ≠ c := by rintro rfl; exact h h1
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [this, if_neg h]; rfl

theorem rankIn_le (S : Finset ℕ) (c : ℕ) : rankIn S c ≤ c := by
  induction c with
  | zero => rw [rankIn_zero]
  | succ c ih => rw [rankIn_succ]; unfold ind; split_ifs <;> omega

theorem rankIn_sdiff_Ico (S : Finset ℕ) (P R z : ℕ) (hsub : Finset.Ico P R ⊆ S)
    (hz : z ≤ P ∨ R ≤ z) :
    rankIn (S \ Finset.Ico P R) z = rankIn S z - (if R ≤ z then R - P else 0) := by
  unfold rankIn
  have h1 : (S \ Finset.Ico P R).filter (fun y => y < z) =
      S.filter (fun y => y < z) \ (Finset.Ico P R).filter (fun y => y < z) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico]; tauto
  have h2 : (Finset.Ico P R).filter (fun y => y < z) ⊆ S.filter (fun y => y < z) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hsub hy.1, hy.2⟩
  rw [h1, Finset.card_sdiff_of_subset h2]
  congr 1
  by_cases hR : R ≤ z
  · rw [if_pos hR]
    have : (Finset.Ico P R).filter (fun y => y < z) = Finset.Ico P R := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  · rw [if_neg hR]
    have : (Finset.Ico P R).filter (fun y => y < z) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.card_empty]

/-- The rank of a position as computed by the program. -/
def rankF (sp c rnk P Q R n1 d1 RP : ℕ) : ℕ :=
  if sp = 0 then rnk
  else if c < P then rnk + n1
  else if c < R then (if c < Q then c - P else c - Q + d1)
  else rnk - RP + n1

theorem rankN_eq (S : Finset ℕ) (p : ℕ) :
    rankN S p = rankF (if useSplit S then 1 else 0) p (rankIn S p) (splitP S)
      (splitP S + splitN1 S) (splitR S) (splitN1 S)
      (splitN1 S + (S.card - (splitR S - splitP S))) (splitR S - splitP S) := by
  unfold rankN rankF
  by_cases hsp : useSplit S
  · rw [if_pos hsp, if_pos hsp, if_neg (by norm_num)]
    obtain ⟨h1, h2, -⟩ := splitC_spec S hsp
    have hsub : Finset.Ico (splitP S) (splitR S) ⊆ S := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      exact h2 y hy.1 hy.2
    have hD : (splitD S).card = S.card - (splitR S - splitP S) := by
      unfold splitD
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Ico]
    unfold splitRank splitQ
    by_cases hP : p < splitP S
    · rw [if_neg (by omega), if_pos hP]
      unfold splitD
      rw [rankIn_sdiff_Ico S _ _ _ hsub (Or.inl hP.le), if_neg (by omega)]
      omega
    · rw [if_neg hP]
      by_cases hR : p < splitR S
      · rw [if_pos ⟨by omega, hR⟩, if_pos hR, hD]
        split_ifs <;> omega
      · rw [if_neg (by omega), if_neg hR]
        unfold splitD
        rw [rankIn_sdiff_Ico S _ _ _ hsub (Or.inr (by omega)), if_pos (by omega)]
        omega
  · rw [if_neg hsp, if_neg hsp, if_pos rfl]

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### The three pieces -/

/-- The position of an element in the arc, as computed by the program. -/
def arcU (rk N a : ℕ) : ℕ := if rk + N - a < N then rk + N - a else rk + N - a - N

theorem mod_cases (x N : ℕ) (_hN : 0 < N) (h : x < 2 * N) :
    x % N = if x < N then x else x - N := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem arc_arith (r q k N a : ℕ) (hN : N = 2 * k + 1) (hr : r < N) (hq : q < N)
    (ha : a = if q + 1 < N then q + 1 else 0) :
    (r + N - (q + 1) % N) % N = arcU r N a ∧
    ((r + N - (q + k + 1) % N) % N < k ↔ k ≤ arcU r N a ∧ arcU r N a < 2 * k) ∧
    (2 * k ≤ arcU r N a ↔ r = q) ∧ arcU r N a < N := by
  have h1 : (q + 1) % N = a := by
    rw [ha]; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : q + 1 = N := by omega
      rw [this, Nat.mod_self]
  have h2 := mod_cases (q + k + 1) N (by omega) (by omega)
  have ha' : a ≤ q + 1 ∧ a < N ∧ (q + 1 < N → a = q + 1) ∧ (¬ q + 1 < N → a = 0) := by
    rw [ha]; split_ifs <;> omega
  have h3 := mod_cases (r + N - a) N (by omega) (by omega)
  have hlt := Nat.mod_lt (q + k + 1) (show 0 < N by omega)
  have h4 := mod_cases (r + N - (q + k + 1) % N) N (by omega) (by omega)
  rw [h1, h4, h2]
  unfold arcU
  refine ⟨h3, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- Interface between the mathematics and the program for the three pieces. -/
structure Pieces (S SB SB2 : Finset ℕ) (xv N a k sp P Q R n1 d1 RP : ℕ) : Prop where
  hB : ∀ p, p ∈ SB ↔ p ∈ S ∧ arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < k
  hX : ∀ p, p = xv ↔ p ∈ S ∧ 2 * k ≤ arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a
  hB2 : ∀ p, p ∈ SB2 ↔ p ∈ S ∧ k ≤ arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a ∧
    arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < 2 * k

theorem pieces_of (w : ℕ) (hw : 0 < w) (j q : ℕ) (X : Finset (Fin w)) (hX : InLevel (j + 2) X)
    (hq : q < X.card) (a sp P Q R n1 d1 RP : ℕ)
    (ha : a = if q + 1 < X.card then q + 1 else 0)
    (hrk : ∀ p, rankF sp p (rankIn (vs X) p) P Q R n1 d1 RP = rankN (vs X) p) :
    Pieces (vs X) (vs (childArc (ordC w hw X) X.card (2 ^ (j + 1) - 1) q))
      (vs (childArc (ordC w hw X) X.card (2 ^ (j + 1) - 1) (q + (2 ^ (j + 1) - 1))))
      (ordC w hw X q).val X.card a (2 ^ (j + 1) - 1) sp P Q R n1 d1 RP := by
  have hN : X.card = 2 * (2 ^ (j + 1) - 1) + 1 := by
    have h1 := hX.1
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have h3 : 0 < 2 ^ (j + 1) := by positivity
    omega
  have hm1 := mem_childArc_ordC w hw j X hX q
  have hm2 := mem_childArc_ordC w hw j X hX (q + (2 ^ (j + 1) - 1))
  obtain ⟨hxX, hxq⟩ := rankC_ordC w hw j X hX q hq
  generalize 2 ^ (j + 1) - 1 = k at hN hm1 hm2 ⊢
  generalize childArc (ordC w hw X) X.card k q = B1 at hm1 ⊢
  generalize childArc (ordC w hw X) X.card k (q + k) = B2 at hm2 ⊢
  have key : ∀ p (h : p < w), (⟨p, h⟩ : Fin w) ∈ X →
      (((⟨p, h⟩ : Fin w) ∈ B1) ↔ arcU (rankN (vs X) p) X.card a < k) ∧
      (p = (ordC w hw X q).val ↔ 2 * k ≤ arcU (rankN (vs X) p) X.card a) ∧
      (((⟨p, h⟩ : Fin w) ∈ B2) ↔ k ≤ arcU (rankN (vs X) p) X.card a ∧
        arcU (rankN (vs X) p) X.card a < 2 * k) := by
    intro p h hy
    obtain ⟨hr, hord, -⟩ := ordC_rankC w hw j X hX ⟨p, h⟩ hy
    have hrr : rankC X ⟨p, h⟩ = rankN (vs X) p := rfl
    obtain ⟨e1, e2, e3, -⟩ := arc_arith (rankC X ⟨p, h⟩) q k X.card a hN hr hq ha
    rw [hrr] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, hrr, e1]; simp [hy]
    · rw [e3]
      constructor
      · intro hp
        have : (⟨p, h⟩ : Fin w) = ordC w hw X q := Fin.ext hp
        rw [← hrr, this, hxq]
      · intro hrq
        rw [← hrr] at hrq
        rw [← hrq, hord]
    · rw [hm2, hrr, e2]; simp [hy]
  have sub1 : ∀ p, p ∈ vs B1 → p ∈ vs X := by
    intro p hp
    obtain ⟨h, hp⟩ := (mem_vs _ _).1 hp
    exact (mem_vs _ _).2 ⟨h, ((hm1 _).1 hp).1⟩
  have sub2 : ∀ p, p ∈ vs B2 → p ∈ vs X := by
    intro p hp
    obtain ⟨h, hp⟩ := (mem_vs _ _).1 hp
    exact (mem_vs _ _).2 ⟨h, ((hm2 _).1 hp).1⟩
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hrk]
    constructor
    · intro hp
      have hpS := sub1 p hp
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact ⟨hpS, (key p h hy).1.1 ((mem_vs _ _).1 hp).2⟩
    · rintro ⟨hpS, hu⟩
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact (mem_vs _ _).2 ⟨h, (key p h hy).1.2 hu⟩
  · rw [hrk]
    constructor
    · intro hp
      have hpS : p ∈ vs X := by rw [hp]; exact (val_mem_vs _ _).2 hxX
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact ⟨hpS, (key p h hy).2.1.1 hp⟩
    · rintro ⟨hpS, hu⟩
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact (key p h hy).2.1.2 hu
  · rw [hrk]
    constructor
    · intro hp
      have hpS := sub2 p hp
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact ⟨hpS, (key p h hy).2.2.1 ((mem_vs _ _).1 hp).2⟩
    · rintro ⟨hpS, hu⟩
      obtain ⟨h, hy⟩ := (mem_vs _ _).1 hpS
      exact (mem_vs _ _).2 ⟨h, (key p h hy).2.2.2 hu⟩

/-! ### The pre-pass: split data -/

/-- `{a, …, b - 1}` is a maximal interval of `S` (when `a < b`). -/
def MaxRun (S : Finset ℕ) (a b : ℕ) : Prop :=
  (∀ y, a ≤ y → y < b → y ∈ S) ∧ b ∉ S ∧ ∀ x ∈ S, x + 1 ≠ a

theorem maxRun_unique {S : Finset ℕ} {a a' b : ℕ} (h : MaxRun S a b) (h' : MaxRun S a' b)
    (ha : a < b) (ha' : a' < b) : a = a' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2.2 (a' - 1) (h.1 _ (by omega) (by omega)) (by omega)
  · exact h.2.2 (a - 1) (h'.1 _ (by omega) (by omega)) (by omega)

/-- The state of the pre-pass. -/
structure PreSt where
  cs : ℕ
  nR : ℕ
  fd : ℕ
  P : ℕ
  R : ℕ
  gf : ℕ
  G1 : ℕ
  rG : ℕ

/-- One step of the pre-pass, at cut `c`. -/
def preStep (m3 c gIn fIn rnk : ℕ) (st : PreSt) : PreSt :=
  if gIn = 0 then (if fIn = 0 then st else { st with cs := c })
  else if fIn = 0 then
    (if c < st.cs + m3 then
      (if st.gf = 0 then { st with nR := st.nR + 1, gf := 1, G1 := c, rG := rnk - 1 }
        else { st with nR := st.nR + 1 })
    else { st with nR := st.nR + 1, fd := 1, P := st.cs, R := c })
  else st

structure PreInv (S : Finset ℕ) (m c : ℕ) (st : PreSt) : Prop where
  hnR : st.nR = ((rightEnds S).filter fun y => y + 1 < c).card
  hcs : c ≠ 0 → c - 1 ∈ S →
    st.cs < c ∧ (∀ y, st.cs ≤ y → y < c → y ∈ S) ∧ ∀ x ∈ S, x + 1 ≠ st.cs
  hfd : (st.fd = 1 ∧ MaxRun S st.P st.R ∧ st.P + m + 3 ≤ st.R ∧ st.R < c) ∨
    (st.fd = 0 ∧ ∀ a b, MaxRun S a b → a + m + 3 ≤ b → c ≤ b)
  hgf : (st.gf = 1 ∧ st.G1 ≠ 0 ∧ st.G1 < c ∧ st.G1 - 1 ∈ rightEnds S ∧
      (∀ a, MaxRun S a st.G1 → st.G1 < a + m + 3) ∧
      (∀ y ∈ rightEnds S, y + 1 < st.G1 → ∃ a, MaxRun S a (y + 1) ∧ a + m + 3 ≤ y + 1) ∧
      st.rG = rankIn S (st.G1 - 1)) ∨
    (st.gf = 0 ∧ ∀ y ∈ rightEnds S, y + 1 < c → ∃ a, MaxRun S a (y + 1) ∧ a + m + 3 ≤ y + 1)

theorem pre_init (S : Finset ℕ) (m : ℕ) : PreInv S m 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨by simp, fun h => absurd rfl h, Or.inr ⟨rfl, fun _ _ _ _ => Nat.zero_le _⟩,
    Or.inr ⟨rfl, fun _ _ h => absurd h (by omega)⟩⟩

theorem pre_step (S : Finset ℕ) (m c : ℕ) (st : PreSt) (h : PreInv S m c st) :
    PreInv S m (c + 1)
      (preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st) := by
  obtain ⟨hnR, hcs, hfd, hgf⟩ := h
  have key1 : ∀ y ∈ rightEnds S, y + 1 = c → (c ≠ 0 ∧ c - 1 ∈ S) ∧ c ∉ S := by
    intro y hy hyc
    simp only [rightEnds, Finset.mem_filter] at hy
    subst hyc
    exact ⟨⟨by omega, by simpa using hy.1⟩, hy.2⟩
  have key2 : ∀ a b, MaxRun S a b → a + m + 3 ≤ b → b = c → (c ≠ 0 ∧ c - 1 ∈ S) ∧ c ∉ S := by
    intro a b hab hl hbc
    subst hbc
    exact ⟨⟨by omega, hab.1 _ (by omega) (by omega)⟩, hab.2.1⟩
  by_cases hend : (c ≠ 0 ∧ c - 1 ∈ S) ∧ c ∉ S
  · -- a run ends at cut `c`
    obtain ⟨hg, hf⟩ := hend
    obtain ⟨hc1, hc2, hc3⟩ := hcs hg.1 hg.2
    have hrun : MaxRun S st.cs c := ⟨hc2, hf, hc3⟩
    have hcard : ((rightEnds S).filter fun y => y + 1 < c + 1).card =
        ((rightEnds S).filter fun y => y + 1 < c).card + 1 := by
      have : (rightEnds S).filter (fun y => y + 1 < c + 1) =
          insert (c - 1) ((rightEnds S).filter fun y => y + 1 < c) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, rightEnds]
        constructor
        · rintro ⟨hy, hlt⟩
          by_cases hyc : y = c - 1
          · exact Or.inl hyc
          · exact Or.inr ⟨hy, by omega⟩
        · rintro (rfl | ⟨hy, hlt⟩)
          · have : c - 1 + 1 = c := by omega
            exact ⟨⟨hg.2, by rw [this]; exact hf⟩, by omega⟩
          · exact ⟨hy, by omega⟩
      rw [this, Finset.card_insert_of_notMem (by simp; omega)]
    have hre : c - 1 ∈ rightEnds S := by
      have : c - 1 + 1 = c := by omega
      simp only [rightEnds, Finset.mem_filter]
      exact ⟨hg.2, by rw [this]; exact hf⟩
    by_cases hlong : c < st.cs + (m + 3)
    · -- a short run
      have hfd' : (st.fd = 1 ∧ MaxRun S st.P st.R ∧ st.P + m + 3 ≤ st.R ∧ st.R < c + 1) ∨
          (st.fd = 0 ∧ ∀ a b, MaxRun S a b → a + m + 3 ≤ b → c + 1 ≤ b) := by
        rcases hfd with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2, h3, by omega⟩
        · refine Or.inr ⟨h1, fun a b hab hl => ?_⟩
          have hle := h2 a b hab hl
          by_contra hlt
          have hbc : b = c := by omega
          subst hbc
          have := maxRun_unique hab hrun (by omega) hc1
          omega
      by_cases hgf0 : st.gf = 0
      · have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
            { st with nR := st.nR + 1, gf := 1, G1 := c, rG := rankIn S c - 1 } := by
          simp [preStep, ind, hg, hf, hlong, hgf0]
        rw [hst]
        refine ⟨by simp only; rw [hcard, hnR], fun _ hcS => absurd (by simpa using hcS) hf,
          hfd', Or.inl ⟨rfl, hg.1, by simp, hre, ?_, ?_, ?_⟩⟩
        · intro a ha
          show c < a + m + 3
          by_cases hac : a < c
          · have := maxRun_unique ha hrun hac hc1
            omega
          · omega
        · rcases hgf with ⟨h1, -⟩ | ⟨-, h2⟩
          · omega
          · exact h2
        · show rankIn S c - 1 = rankIn S (c - 1)
          have h1 := rankIn_succ S (c - 1)
          have h2 : c - 1 + 1 = c := by omega
          rw [h2] at h1
          rw [h1]; simp [ind, hg.2]
      · have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
            { st with nR := st.nR + 1 } := by
          simp [preStep, ind, hg, hf, hlong, hgf0]
        rw [hst]
        refine ⟨by simp only; rw [hcard, hnR], fun _ hcS => absurd (by simpa using hcS) hf,
          hfd', ?_⟩
        rcases hgf with ⟨h1, h2, h3, h4⟩ | ⟨h1, -⟩
        · exact Or.inl ⟨h1, h2, by simp only; omega, h4⟩
        · exact absurd h1 hgf0
    · -- the long run
      have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
          { st with nR := st.nR + 1, fd := 1, P := st.cs, R := c } := by
        simp [preStep, ind, hg, hf, hlong]
      rw [hst]
      refine ⟨by simp only; rw [hcard, hnR], fun _ hcS => absurd (by simpa using hcS) hf,
        Or.inl ⟨rfl, hrun, by simp only; omega, by simp⟩, ?_⟩
      rcases hgf with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by simp only; omega, h4⟩
      · refine Or.inr ⟨h1, fun y hy hlt => ?_⟩
        by_cases hyc : y + 1 < c
        · exact h2 y hy hyc
        · have : y + 1 = c := by omega
          rw [this]
          exact ⟨st.cs, hrun, by omega⟩
  · -- no run ends at cut `c`
    have hsame : ((rightEnds S).filter fun y => y + 1 < c + 1) =
        ((rightEnds S).filter fun y => y + 1 < c) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy, hlt⟩
        refine ⟨hy, ?_⟩
        by_contra hge
        exact hend (key1 y hy (by omega))
      · rintro ⟨hy, hlt⟩
        exact ⟨hy, by omega⟩
    have hfd' : ∀ P R fd, ((fd = 1 ∧ MaxRun S P R ∧ P + m + 3 ≤ R ∧ R < c) ∨
          (fd = 0 ∧ ∀ a b, MaxRun S a b → a + m + 3 ≤ b → c ≤ b)) →
        ((fd = 1 ∧ MaxRun S P R ∧ P + m + 3 ≤ R ∧ R < c + 1) ∨
          (fd = 0 ∧ ∀ a b, MaxRun S a b → a + m + 3 ≤ b → c + 1 ≤ b)) := by
      rintro P R fd (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2, h3, by omega⟩
      · refine Or.inr ⟨h1, fun a b hab hl => ?_⟩
        have hle := h2 a b hab hl
        by_contra hlt
        exact hend (key2 a b hab hl (by omega))
    have hgf' : (st.gf = 1 ∧ st.G1 ≠ 0 ∧ st.G1 < c + 1 ∧ st.G1 - 1 ∈ rightEnds S ∧
          (∀ a, MaxRun S a st.G1 → st.G1 < a + m + 3) ∧
          (∀ y ∈ rightEnds S, y + 1 < st.G1 → ∃ a, MaxRun S a (y + 1) ∧ a + m + 3 ≤ y + 1) ∧
          st.rG = rankIn S (st.G1 - 1)) ∨
        (st.gf = 0 ∧ ∀ y ∈ rightEnds S, y + 1 < c + 1 →
          ∃ a, MaxRun S a (y + 1) ∧ a + m + 3 ≤ y + 1) := by
      rcases hgf with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by omega, h4⟩
      · refine Or.inr ⟨h1, fun y hy hlt => ?_⟩
        by_cases hyc : y + 1 < c
        · exact h2 y hy hyc
        · exact absurd (key1 y hy (by omega)) hend
    by_cases hg : c ≠ 0 ∧ c - 1 ∈ S
    · have hf : c ∈ S := by
        by_contra hf; exact hend ⟨hg, hf⟩
      have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
          st := by
        simp [preStep, ind, hg, hf]
      rw [hst]
      obtain ⟨hc1, hc2, hc3⟩ := hcs hg.1 hg.2
      refine ⟨by rw [hsame, hnR], fun _ _ => ⟨by omega, fun y hy1 hy2 => ?_, hc3⟩,
        hfd' _ _ _ hfd, hgf'⟩
      by_cases hyc : y = c
      · rw [hyc]; exact hf
      · exact hc2 y hy1 (by omega)
    · by_cases hf : c ∈ S
      · have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
            { st with cs := c } := by
          simp only [preStep, ind, if_neg hg, if_pos hf]
          simp
        rw [hst]
        refine ⟨by simp only; rw [hsame, hnR], fun _ _ => ⟨by simp, fun y hy1 hy2 => ?_, ?_⟩,
          hfd' _ _ _ hfd, hgf'⟩
        · have : y = c := by simp only at hy1; omega
          rw [this]; exact hf
        · intro x hx hxc
          simp only at hxc
          exact hg ⟨by omega, by rw [← hxc]; simpa using hx⟩
      · have hst : preStep (m + 3) c (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (rankIn S c) st =
            st := by
          simp only [preStep, ind, if_neg hg, if_neg hf]
          simp
        rw [hst]
        exact ⟨by rw [hsame, hnR], fun _ hcS => absurd (by simpa using hcS) hf,
          hfd' _ _ _ hfd, hgf'⟩

theorem pre_final (S : Finset ℕ) (m n : ℕ) (st : PreSt) (h : PreInv S m n st)
    (hS : ∀ y ∈ S, y + 1 < n) (hm : m = halfCard S) :
    (useSplit S ↔ st.nR = 64 ∧ st.fd = 1) ∧
    (useSplit S → splitP S = st.P ∧ splitR S = st.R ∧
      splitN1 S = m + 1 - (st.rG - (if st.R < st.G1 then st.R - st.P else 0))) := by
  obtain ⟨hnR, -, hfd, hgf⟩ := h
  subst hm
  have hcard : st.nR = (rightEnds S).card := by
    rw [hnR]; congr 1
    apply Finset.filter_true_of_mem
    intro y hy
    exact hS y (Finset.mem_filter.1 hy).1
  obtain ⟨hu1, hu2⟩ := splitC_unique S
  rcases hfd with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · obtain ⟨hP, hR⟩ := hu2 st.P st.R h3 h2.1 h2.2.1 h2.2.2
    have hne : (longStarts S).Nonempty := hu1.2 ⟨st.P, st.R, h3, h2.1, h2.2.1, h2.2.2⟩
    refine ⟨?_, fun hsp => ⟨hP, hR, ?_⟩⟩
    · unfold useSplit
      rw [hcard]
      constructor
      · rintro ⟨hc, -⟩; exact ⟨hc, h1⟩
      · rintro ⟨hc, -⟩; exact ⟨hc, hne⟩
    · obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := splitC_spec S hsp
      rw [hP, hR] at s1 s2
      rw [hR] at s3
      rw [hP] at s4
      rw [hR] at s5
      rw [s5] at s6 s7
      have hG := Finset.mem_erase.1 s6
      have hsub : Finset.Ico st.P st.R ⊆ S := by
        intro y hy
        rw [Finset.mem_Ico] at hy
        exact s2 y hy.1 hy.2
      rcases hgf with ⟨g1, g2, g3, g4, g5, g6, g7⟩ | ⟨g1, g2⟩
      · have hgne : st.G1 - 1 ≠ st.R - 1 := by
          intro heq
          have : st.G1 = st.R := by omega
          have := g5 st.P (this ▸ h2)
          omega
        have hle : splitG S ≤ st.G1 - 1 := s7 _ (Finset.mem_erase.2 ⟨hgne, g4⟩)
        have hGeq : splitG S = st.G1 - 1 := by
          by_contra hne'
          obtain ⟨a, ha1, ha2⟩ := g6 (splitG S) hG.2 (by omega)
          have := (hu2 a (splitG S + 1) ha2 ha1.1 ha1.2.1 ha1.2.2).2
          omega
        have hmemG : st.G1 - 1 ∈ S ∧ st.G1 - 1 + 1 ∉ S := by
          simpa [rightEnds] using g4
        have hz : st.G1 - 1 ≤ st.P ∨ st.R ≤ st.G1 - 1 := by
          by_contra hcon
          have h5 : st.G1 - 1 + 1 < st.R := by omega
          exact hmemG.2 (s2 _ (by omega) h5)
        unfold splitN1 splitD
        rw [hP, hR, hGeq, rankIn_sdiff_Ico S _ _ _ hsub hz, g7]
        have hiff : (st.R ≤ st.G1 - 1) ↔ (st.R < st.G1) := by omega
        simp only [hiff]
      · exfalso
        obtain ⟨a, ha1, ha2⟩ := g2 (splitG S) hG.2 (hS _ (Finset.mem_filter.1 hG.2).1)
        have := (hu2 a (splitG S + 1) ha2 ha1.1 ha1.2.1 ha1.2.2).2
        omega
  · have hno : ¬ (longStarts S).Nonempty := by
      intro hne
      obtain ⟨a, b, hl, hab1, hab2, hab3⟩ := hu1.1 hne
      have := h2 a b ⟨hab1, hab2, hab3⟩ hl
      have := hS (b - 1) (hab1 _ (by omega) (by omega))
      omega
    refine ⟨?_, fun hsp => absurd hsp.2 hno⟩
    constructor
    · intro hsp; exact absurd hsp.2 hno
    · rintro ⟨-, hf⟩; omega

/-- The constants computed after the pre-pass give the concrete rank. -/
theorem split_consts (S : Finset ℕ) (m n N : ℕ) (st : PreSt) (h : PreInv S m n st)
    (hS : ∀ y ∈ S, y + 1 < n) (hm : m = halfCard S) (hN : N = S.card) (sp n1 : ℕ)
    (hsp : sp = if st.nR = 64 ∧ st.fd = 1 then 1 else 0)
    (hn1 : n1 = m + 1 - (st.rG - (if st.R < st.G1 then st.R - st.P else 0))) (p : ℕ) :
    rankF sp p (rankIn S p) st.P (st.P + n1) st.R n1 (n1 + (N - (st.R - st.P))) (st.R - st.P) =
      rankN S p := by
  obtain ⟨f1, f2⟩ := pre_final S m n st h hS hm
  rw [rankN_eq]
  by_cases hu : useSplit S
  · obtain ⟨e1, e2, e3⟩ := f2 hu
    rw [hsp, if_pos (f1.1 hu), if_pos hu, hn1, e1, e2, e3, hN]
  · rw [hsp, if_neg (fun hc => hu (f1.2 hc)), if_neg hu]
    simp [rankF]

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### A small command language with shift loops as primitives -/

section lang

variable {x : List Bool} {w : ℕ}

theorem rg_eq_iff (i j : ℕ) : rg i = rg j ↔ i % 512 = j % 512 := by
  simp [rg, Fin.ext_iff]

theorem rg_val' (k : ℕ) : (rg k).val = k % 512 := rfl

theorem setReg_self_eq (s : St NR) (r : Reg) (v : ℕ) (h : s.reg r = v) : setReg s r v = s := by
  cases s
  simp only [setReg, St.mk.injEq, and_true]
  simp only at h
  rw [← h, Function.update_eq_self]

theorem setReg_idem (s : St NR) (r : Reg) (a b : ℕ) :
    setReg (setReg s r a) r b = setReg s r b := by
  simp [setReg]

theorem setReg_comm (s : St NR) {r t : Reg} (h : r ≠ t) (a b : ℕ) :
    setReg (setReg s r a) t b = setReg (setReg s t b) r a := by
  simp only [setReg, St.mk.injEq, and_true]
  exact Function.update_comm h a b s.reg

/-- Register operations. -/
inductive ROp where
  | inc (r : Reg)
  | dec (r : Reg)
  | clr (r : Reg)
  | mov (r t : Reg)
  | add (r t : Reg)
  | sub (r t : Reg)

def ROp.toOp : ROp → Op NR
  | .inc r => .inc r
  | .dec r => .dec r
  | .clr r => .clr r
  | .mov r t => .mov r t
  | .add r t => .add r t
  | .sub r t => .sub r t

def ROp.dst : ROp → Reg
  | .inc r => r
  | .dec r => r
  | .clr r => r
  | .mov r _ => r
  | .add r _ => r
  | .sub r _ => r

/-- Commands: register operations, shifts by the value of a register, sequencing and
branching. -/
inductive Cmd where
  | skip
  | op (o : ROp)
  | shl (r n : Reg)
  | shr (r n : Reg)
  | seq (p q : Cmd)
  | ite (c : Cond NR) (p q : Cmd)

/-- The counter of the shift loops. -/
abbrev rT : Reg := rg 160

def shlP (r n : Reg) : Prog NR :=
  .seq (.op (.mov rT n)) (.loop (.neg (.zero rT)) (.seq (.op (.shl r)) (.op (.dec rT))))

def shrP (r n : Reg) : Prog NR :=
  .seq (.op (.mov rT n)) (.loop (.neg (.zero rT)) (.seq (.op (.shr r)) (.op (.dec rT))))

def Cmd.comp : Cmd → Prog NR
  | .skip => .skip
  | .op o => .op o.toOp
  | .shl r n => shlP r n
  | .shr r n => shrP r n
  | .seq p q => .seq p.comp q.comp
  | .ite c p q => .ite c p.comp q.comp

/-- The final state. -/
def Cmd.ev (x : List Bool) (w : ℕ) : Cmd → St NR → St NR
  | .skip, s => s
  | .op o, s => o.toOp.sem x w s
  | .shl r n, s => setReg (setReg s rT 0) r (s.reg r * 2 ^ s.reg n % 2 ^ w)
  | .shr r n, s => setReg (setReg s rT 0) r (s.reg r / 2 ^ s.reg n)
  | .seq p q, s => q.ev x w (p.ev x w s)
  | .ite c p q, s => if c.eval x s = true then p.ev x w s else q.ev x w s

/-- A bound for the running time. -/
def Cmd.tm (x : List Bool) (w : ℕ) : Cmd → St NR → ℕ
  | .skip, _ => 0
  | .op _, _ => 1
  | .shl _ n, s => 3 * s.reg n + 2
  | .shr _ n, s => 3 * s.reg n + 2
  | .seq p q, s => p.tm x w s + q.tm x w (p.ev x w s)
  | .ite _ p q, s => p.tm x w s + q.tm x w s + 1

/-- The registers written. -/
def Cmd.wr : Cmd → List ℕ
  | .skip => []
  | .op o => [o.dst.val]
  | .shl r _ => [r.val, 160]
  | .shr r _ => [r.val, 160]
  | .seq p q => p.wr ++ q.wr
  | .ite _ p q => p.wr ++ q.wr

/-- Shifts never target the shift counter. -/
def Cmd.wf : Cmd → Bool
  | .skip => true
  | .op _ => true
  | .shl r _ => decide (r.val ≠ 160)
  | .shr r _ => decide (r.val ≠ 160)
  | .seq p q => p.wf && q.wf
  | .ite _ p q => p.wf && q.wf

theorem shl_loop (r : Reg) (hr : r ≠ rT) : ∀ (k : ℕ) (s : St NR), s.reg rT = k →
    s.reg r < 2 ^ w →
    Exec x w (.loop (.neg (.zero rT)) (.seq (.op (.shl r)) (.op (.dec rT)))) s
      (setReg (setReg s rT 0) r (s.reg r * 2 ^ k % 2 ^ w)) (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs hv
    have h1 : setReg s rT 0 = s := setReg_self_eq s rT 0 hs
    have h2 : setReg s r (s.reg r * 2 ^ 0 % 2 ^ w) = s :=
      setReg_self_eq s r _ (by rw [pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hv])
    rw [h1, h2]
    exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs hv
    have hb : Exec x w (.seq (.op (.shl r)) (.op (.dec rT))) s
        (Op.sem x w (.dec rT) (Op.sem x w (.shl r) s)) 2 := .seq (.op _ _) (.op _ _)
    have hs1 : Op.sem x w (.dec rT) (Op.sem x w (.shl r) s) =
        setReg (setReg s r (2 * s.reg r % 2 ^ w)) rT k := by
      simp [Op.sem, setReg, hr.symm, hs]
    rw [hs1] at hb
    have h2 := ih (setReg (setReg s r (2 * s.reg r % 2 ^ w)) rT k) (by simp)
      (by rw [setReg_reg_ne _ _ hr, setReg_reg_self]; exact Nat.mod_lt _ (by positivity))
    have := Exec.loopT (c := .neg (.zero rT)) (by simp [Cond.eval, hs]) hb h2
    have hfin : setReg (setReg (setReg (setReg s r (2 * s.reg r % 2 ^ w)) rT k) rT 0) r
        ((setReg (setReg s r (2 * s.reg r % 2 ^ w)) rT k).reg r * 2 ^ k % 2 ^ w) =
        setReg (setReg s rT 0) r (s.reg r * 2 ^ (k + 1) % 2 ^ w) := by
      rw [setReg_reg_ne _ _ hr, setReg_reg_self, setReg_idem, setReg_comm _ hr, setReg_idem]
      congr 1
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
      congr 1; ring
    rw [hfin] at this
    have ht : 2 + (3 * k + 1) + 1 = 3 * (k + 1) + 1 := by ring
    rw [ht] at this
    exact this

theorem shr_loop (r : Reg) (hr : r ≠ rT) : ∀ (k : ℕ) (s : St NR), s.reg rT = k →
    Exec x w (.loop (.neg (.zero rT)) (.seq (.op (.shr r)) (.op (.dec rT)))) s
      (setReg (setReg s rT 0) r (s.reg r / 2 ^ k)) (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h1 : setReg s rT 0 = s := setReg_self_eq s rT 0 hs
    have h2 : setReg s r (s.reg r / 2 ^ 0) = s := setReg_self_eq s r _ (by simp)
    rw [h1, h2]
    exact .loopF (by simp [Cond.eval, hs])
  | succ k ih =>
    intro s hs
    have hb : Exec x w (.seq (.op (.shr r)) (.op (.dec rT))) s
        (Op.sem x w (.dec rT) (Op.sem x w (.shr r) s)) 2 := .seq (.op _ _) (.op _ _)
    have hs1 : Op.sem x w (.dec rT) (Op.sem x w (.shr r) s) =
        setReg (setReg s r (s.reg r / 2)) rT k := by
      simp [Op.sem, setReg, hr.symm, hs]
    rw [hs1] at hb
    have h2 := ih (setReg (setReg s r (s.reg r / 2)) rT k) (by simp)
    have := Exec.loopT (c := .neg (.zero rT)) (by simp [Cond.eval, hs]) hb h2
    have hfin : setReg (setReg (setReg (setReg s r (s.reg r / 2)) rT k) rT 0) r
        ((setReg (setReg s r (s.reg r / 2)) rT k).reg r / 2 ^ k) =
        setReg (setReg s rT 0) r (s.reg r / 2 ^ (k + 1)) := by
      rw [setReg_reg_ne _ _ hr, setReg_reg_self, setReg_idem, setReg_comm _ hr, setReg_idem]
      congr 1
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hfin] at this
    have ht : 2 + (3 * k + 1) + 1 = 3 * (k + 1) + 1 := by ring
    rw [ht] at this
    exact this

theorem reg_ne_rT {r : Reg} (h : decide (r.val ≠ 160) = true) : r ≠ rT := by
  intro e
  have h' : r.val ≠ 160 := by simpa using h
  rw [e] at h'
  exact h' rfl

theorem Cmd.exec : ∀ (C : Cmd), C.wf = true → ∀ s : St NR, RegOK w s →
    ∃ t, t ≤ C.tm x w s ∧ Exec x w C.comp s (C.ev x w s) t := by
  intro C
  induction C with
  | skip => intro _ s _; exact ⟨0, le_rfl, .skip s⟩
  | op o => intro _ s _; exact ⟨1, le_rfl, .op _ s⟩
  | shl r n =>
    intro h s hs
    have hr := reg_ne_rT h
    have h1 : Exec x w (.op (.mov rT n)) s (setReg s rT (s.reg n)) 1 := .op _ s
    have h2 := shl_loop (x := x) (w := w) r hr (s.reg n) (setReg s rT (s.reg n)) (by simp)
      (by rw [setReg_reg_ne _ _ hr]; exact hs r)
    rw [setReg_idem, setReg_reg_ne _ _ hr] at h2
    exact ⟨1 + (3 * s.reg n + 1), by simp only [Cmd.tm]; omega, .seq h1 h2⟩
  | shr r n =>
    intro h s hs
    have hr := reg_ne_rT h
    have h1 : Exec x w (.op (.mov rT n)) s (setReg s rT (s.reg n)) 1 := .op _ s
    have h2 := shr_loop (x := x) (w := w) r hr (s.reg n) (setReg s rT (s.reg n)) (by simp)
    rw [setReg_idem, setReg_reg_ne _ _ hr] at h2
    exact ⟨1 + (3 * s.reg n + 1), by simp only [Cmd.tm]; omega, .seq h1 h2⟩
  | seq p q ihp ihq =>
    intro h s hs
    simp only [Cmd.wf, Bool.and_eq_true] at h
    obtain ⟨t₁, h₁, e₁⟩ := ihp h.1 s hs
    obtain ⟨t₂, h₂, e₂⟩ := ihq h.2 (p.ev x w s) (e₁.regOK hs)
    exact ⟨t₁ + t₂, by simp only [Cmd.tm]; omega, .seq e₁ e₂⟩
  | ite c p q ihp ihq =>
    intro h s hs
    simp only [Cmd.wf, Bool.and_eq_true] at h
    by_cases hc : c.eval x s = true
    · obtain ⟨t₁, h₁, e₁⟩ := ihp h.1 s hs
      refine ⟨t₁ + 1, by simp only [Cmd.tm]; omega, ?_⟩
      have : Cmd.ev x w (.ite c p q) s = p.ev x w s := by simp [Cmd.ev, hc]
      rw [this]; exact .iteT hc e₁
    · obtain ⟨t₂, h₂, e₂⟩ := ihq h.2 s hs
      refine ⟨t₂ + 1, by simp only [Cmd.tm]; omega, ?_⟩
      have : Cmd.ev x w (.ite c p q) s = q.ev x w s := by simp [Cmd.ev, hc]
      rw [this]; exact .iteF (by simpa using hc) e₂

theorem Cmd.ev_regOK (C : Cmd) (h : C.wf = true) (s : St NR) (hs : RegOK w s) :
    RegOK w (C.ev x w s) := by
  obtain ⟨t, _, e⟩ := Cmd.exec (x := x) (w := w) C h s hs
  exact e.regOK hs

theorem Cmd.ev_frame : ∀ (C : Cmd) (s : St NR) (q : Reg), q.val ∉ C.wr →
    (C.ev x w s).reg q = s.reg q := by
  intro C
  induction C with
  | skip => intro s q _; rfl
  | op o =>
    intro s q hq
    have hne : q ≠ o.dst := by
      intro e; apply hq; rw [e]; simp [Cmd.wr]
    cases o <;> exact setReg_reg_ne _ _ hne
  | shl r n =>
    intro s q hq
    simp only [Cmd.wr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    have h1 : q ≠ r := fun e => hq.1 (by rw [e])
    have h2 : q ≠ rT := fun e => hq.2 (by rw [e]; rfl)
    simp only [Cmd.ev]
    rw [setReg_reg_ne _ _ h1, setReg_reg_ne _ _ h2]
  | shr r n =>
    intro s q hq
    simp only [Cmd.wr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    have h1 : q ≠ r := fun e => hq.1 (by rw [e])
    have h2 : q ≠ rT := fun e => hq.2 (by rw [e]; rfl)
    simp only [Cmd.ev]
    rw [setReg_reg_ne _ _ h1, setReg_reg_ne _ _ h2]
  | seq p q ihp ihq =>
    intro s r hr
    simp only [Cmd.wr, List.mem_append, not_or] at hr
    simp only [Cmd.ev]
    rw [ihq _ _ hr.2, ihp _ _ hr.1]
  | ite c p q ihp ihq =>
    intro s r hr
    simp only [Cmd.wr, List.mem_append, not_or] at hr
    simp only [Cmd.ev]
    split_ifs
    · exact ihp _ _ hr.1
    · exact ihq _ _ hr.2

/-- Register programs never touch the tapes, the heads or the output. -/
theorem Cmd.ev_tape : ∀ (C : Cmd) (s : St NR),
    (C.ev x w s).cat = s.cat ∧ (C.ev x w s).out = s.out ∧ (C.ev x w s).ih = s.ih ∧
      (C.ev x w s).ch = s.ch := by
  intro C
  induction C with
  | skip => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | op o => intro s; cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | shl r n => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | shr r n => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | seq p q ihp ihq =>
    intro s
    obtain ⟨a1, a2, a3, a4⟩ := ihp s
    obtain ⟨b1, b2, b3, b4⟩ := ihq (p.ev x w s)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  | ite c p q ihp ihq =>
    intro s
    simp only [Cmd.ev]
    split_ifs
    · exact ihp s
    · exact ihq s

/-- A counting loop whose body is a command (the body increments the counter itself). -/
theorem loop_cmd (body : Cmd) (hwf : body.wf = true) (I : ℕ → St NR → Prop) (i n : Reg)
    (N B : ℕ) (hI : ∀ k s, I k s → s.reg i = k ∧ s.reg n = N ∧ RegOK w s)
    (hstep : ∀ k s, k < N → I k s → I (k + 1) (body.ev x w s) ∧ body.tm x w s ≤ B) :
    ∀ s, I 0 s →
      Terminates x w (.loop (.lt i n) body.comp) s (fun s' => I N s') ((N + 1) * (B + 1)) := by
  intro s hs
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := body.comp)
    (fun s => ∃ k, k ≤ N ∧ I k s) (fun s => N - s.reg i) B
    (by
      rintro s ⟨k, hk, hIk⟩ hc
      obtain ⟨h1, h2, h3⟩ := hI k s hIk
      simp only [Cond.eval, decide_eq_true_eq, h1, h2] at hc
      obtain ⟨hI', hB⟩ := hstep k s hc hIk
      obtain ⟨t, ht, e⟩ := Cmd.exec (x := x) (w := w) body hwf s h3
      refine ⟨_, t, e, ⟨⟨k + 1, hc, hI'⟩, ?_⟩, ht.trans hB⟩
      rw [(hI _ _ hI').1, h1]; omega)
    s ⟨0, Nat.zero_le _, hs⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk⟩, hc⟩
    obtain ⟨h1, h2, h3⟩ := hI k s' hIk
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt, h1, h2] at hc
    have : k = N := by omega
    rw [← this]; exact hIk
  · rw [(hI 0 s hs).1, Nat.sub_zero]

/-- A straight-line stage. -/
theorem cmd_term (C : Cmd) (hwf : C.wf = true) (s : St NR) (hs : RegOK w s) {Q : St NR → Prop}
    {B : ℕ} (hQ : Q (C.ev x w s)) (hB : C.tm x w s ≤ B) : Terminates x w C.comp s Q B := by
  obtain ⟨t, ht, e⟩ := Cmd.exec (x := x) (w := w) C hwf s hs
  exact ⟨_, t, e, hQ, ht.trans hB⟩

/-! ### Syntactic frames -/

/-- Register operations that write only into registers satisfying `S`. -/
def RegOp (S : Reg → Prop) : Op NR → Prop
  | .inc r => S r
  | .dec r => S r
  | .clr r => S r
  | .mov r _ => S r
  | .add r _ => S r
  | .sub r _ => S r
  | .shl r => S r
  | .shr r => S r
  | _ => False

/-- Programs made of register operations writing only into `S`. -/
def Pure (S : Reg → Prop) : Prog NR → Prop
  | .skip => True
  | .op o => RegOp S o
  | .seq p q => Pure S p ∧ Pure S q
  | .ite _ p q => Pure S p ∧ Pure S q
  | .loop _ p => Pure S p

/-- Only registers in `S` change; tapes, heads and output are untouched. -/
def PFrame (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
    s'.ih = s.ih ∧ s'.ch = s.ch

theorem PFrame.refl (S : Reg → Prop) (s : St NR) : PFrame S s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem PFrame.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : PFrame S s₁ s₂)
    (h₂ : PFrame S s₂ s₃) : PFrame S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1,
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem PFrame.op {S : Reg → Prop} (o : Op NR) (ho : RegOp S o) (s : St NR) :
    PFrame S s (o.sem x w s) := by
  cases o <;> simp only [RegOp] at ho
  all_goals first
    | exact ho.elim
    | exact ⟨fun q hq => setReg_reg_ne _ _ (fun e => hq (e ▸ ho)), rfl, rfl, rfl, rfl⟩

theorem exec_pframe {S : Reg → Prop} {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : Pure S P) : PFrame S s s' := by
  induction he with
  | skip => exact PFrame.refl _ _
  | op o s => exact PFrame.op o hP s
  | seq _ _ ih₁ ih₂ => exact (ih₁ hP.1).trans (ih₂ hP.2)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => exact PFrame.refl _ _
  | loopT _ _ _ ih₁ ih₂ => exact (ih₁ hP).trans (ih₂ hP)

theorem comp_pure (S : Reg → Prop) : ∀ (C : Cmd), (∀ q : Reg, q.val ∈ C.wr → S q) →
    Pure S C.comp := by
  intro C
  induction C with
  | skip => intro _; trivial
  | op o =>
    intro h
    have := h o.dst (by simp [Cmd.wr])
    cases o <;> exact this
  | shl r n =>
    intro h
    exact ⟨h rT (by simp [Cmd.wr, rg_val']), h r (by simp [Cmd.wr]), h rT (by simp [Cmd.wr, rg_val'])⟩
  | shr r n =>
    intro h
    exact ⟨h rT (by simp [Cmd.wr, rg_val']), h r (by simp [Cmd.wr]), h rT (by simp [Cmd.wr, rg_val'])⟩
  | seq p q ihp ihq =>
    intro h
    exact ⟨ihp fun q hq => h q (by simp [Cmd.wr, hq]), ihq fun q hq => h q (by simp [Cmd.wr, hq])⟩
  | ite c p q ihp ihq =>
    intro h
    exact ⟨ihp fun q hq => h q (by simp [Cmd.wr, hq]), ihq fun q hq => h q (by simp [Cmd.wr, hq])⟩

theorem term_pframe {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hP : Pure S P) (h : Terminates x w P s Q B) :
    Terminates x w P s (fun s' => Q s' ∧ PFrame S s s' ∧ (RegOK w s → RegOK w s')) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, exec_pframe he hP, he.regOK⟩, ht⟩

/-- Sequencing a list of commands. -/
def sq : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (sq cs)

end lang

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### Registers -/

abbrev rC : Reg := rg 161
abbrev rEn : Reg := rg 162
abbrev e0 : Reg := rg 163
abbrev e1 : Reg := rg 164
abbrev rK : Reg := rg 165
abbrev rK2 : Reg := rg 166
abbrev rN : Reg := rg 167
abbrev rA : Reg := rg 168
abbrev rM3 : Reg := rg 169
abbrev rsE : Reg := rg 170
abbrev fIn : Reg := rg 171
abbrev gIn : Reg := rg 172
abbrev rnk : Reg := rg 173
abbrev rD : Reg := rg 174
abbrev rU : Reg := rg 175
abbrev rcs : Reg := rg 176
abbrev rnR : Reg := rg 177
abbrev rfd : Reg := rg 178
abbrev rP : Reg := rg 179
abbrev rR : Reg := rg 180
abbrev rgf : Reg := rg 181
abbrev rG1 : Reg := rg 182
abbrev rrG : Reg := rg 183
abbrev rsp : Reg := rg 184
abbrev rQ : Reg := rg 185
abbrev rn1 : Reg := rg 186
abbrev rd1 : Reg := rg 187
abbrev rRP : Reg := rg 188
abbrev rrk : Reg := rg 189
abbrev fB : Reg := rg 190
abbrev fX : Reg := rg 191
abbrev fB2 : Reg := rg 192
abbrev gB : Reg := rg 193
abbrev gX : Reg := rg 194
abbrev gB2 : Reg := rg 195
abbrev rsS : Reg := rg 196
abbrev rsT : Reg := rg 197
abbrev rst : Reg := rg 198
abbrev rsel : Reg := rg 199
abbrev shB : Reg := rg 200
abbrev shBs : Reg := rg 201
abbrev shB2 : Reg := rg 202
abbrev shB2s : Reg := rg 203
abbrev r64 : Reg := rg 204
abbrev rV : Reg := rg 205
abbrev tB : Reg := rg 206
abbrev tX : Reg := rg 207
abbrev tB2 : Reg := rg 208
abbrev rM1 : Reg := rg 209

section phases

variable {x : List Bool} {w : ℕ}

theorem pop_val (v e : ℕ) (hv : v < 2 ^ w) : v - v / 2 ^ e * 2 ^ e % 2 ^ w = v % 2 ^ e := by
  have h1 : v / 2 ^ e * 2 ^ e ≤ v := Nat.div_mul_le_self v _
  rw [Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod v (2 ^ e)
  rw [Nat.mul_comm] at h2
  omega

theorem not_mem_of_subset {a : ℕ} {l l' : List ℕ} (h : a ∉ l) (hs : ∀ i ∈ l', i ∈ l) :
    a ∉ l' := fun h' => h (hs a h')

/-- `d := v % 2 ^ e` and `v := v / 2 ^ e`, clobbering `u`. -/
def popD (v d u e : Reg) : Cmd :=
  sq [.op (.mov d v), .shr v e, .op (.mov u v), .shl u e, .op (.sub d u)]

/-- Advance over cut `c`: compute whether position `c` is in the set. -/
def pAdv : Cmd :=
  sq [.op (.mov rV rsE), popD rV rD rU e1, .op (.mov fIn gIn),
    .ite (.lt rD rC) .skip (.ite (.lt rC rD) .skip
      (sq [.op (.mov rsE rV), .ite (.zero gIn) (.op (.inc fIn)) (.op (.clr fIn))]))]

theorem adv_spec (s : St NR) (hE : s.reg rsE < 2 ^ w) (h1 : 1 < 2 ^ w) :
    ((pAdv.ev x w s).reg fIn = if s.reg rsE % 2 ^ s.reg e1 = s.reg rC then
        (if s.reg gIn = 0 then 1 else 0) else s.reg gIn) ∧
    ((pAdv.ev x w s).reg rsE = if s.reg rsE % 2 ^ s.reg e1 = s.reg rC then
        s.reg rsE / 2 ^ s.reg e1 else s.reg rsE) := by
  simp [pAdv, popD, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg,
    rg_eq_iff, apply_ite St.reg, ite_apply, pop_val _ _ hE]
  constructor <;> split_ifs <;> simp_all [Nat.mod_eq_of_lt] <;> omega

theorem adv_tm (s : St NR) : pAdv.tm x w s ≤ 6 * s.reg e1 + 20 := by
  simp [pAdv, popD, sq, Cmd.tm, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff]
  omega

/-! #### The pre-pass payload -/

def pPre : Cmd :=
  .ite (.zero gIn)
    (.ite (.zero fIn) .skip (.op (.mov rcs rC)))
    (.ite (.zero fIn)
      (sq [.op (.inc rnR), .op (.mov rU rcs), .op (.add rU rM3),
        .ite (.lt rC rU)
          (.ite (.zero rgf)
            (sq [.op (.inc rgf), .op (.mov rG1 rC), .op (.mov rrG rnk), .op (.dec rrG)]) .skip)
          (sq [.op (.clr rfd), .op (.inc rfd), .op (.mov rP rcs), .op (.mov rR rC)])])
      .skip)

def preOf (s : St NR) : PreSt :=
  ⟨s.reg rcs, s.reg rnR, s.reg rfd, s.reg rP, s.reg rR, s.reg rgf, s.reg rG1, s.reg rrG⟩

theorem pre_spec (s : St NR) (h1 : s.reg rnR + 1 < 2 ^ w) (h2 : s.reg rcs + s.reg rM3 < 2 ^ w) :
    preOf (pPre.ev x w s) =
      preStep (s.reg rM3) (s.reg rC) (s.reg gIn) (s.reg fIn) (s.reg rnk) (preOf s) := by
  have h3 : 1 < 2 ^ w := by omega
  by_cases hg : s.reg gIn = 0
  · by_cases hf : s.reg fIn = 0
    · simp [pPre, preStep, preOf, Cmd.ev, Cond.eval, hg, hf]
    · simp [pPre, preStep, preOf, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
        hg, hf]
  · by_cases hf : s.reg fIn = 0
    · by_cases hl : s.reg rC < s.reg rcs + s.reg rM3
      · by_cases hgf : s.reg rgf = 0
        · simp [pPre, preStep, preOf, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg,
            rg_eq_iff, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
            hg, hf, hl, hgf]
        · simp [pPre, preStep, preOf, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg,
            rg_eq_iff, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hg, hf, hl, hgf]
      · simp [pPre, preStep, preOf, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg,
          rg_eq_iff, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
          hg, hf, hl]
    · simp [pPre, preStep, preOf, Cmd.ev, Cond.eval, hg, hf]

theorem pre_tm (s : St NR) : pPre.tm x w s ≤ 20 := by
  simp [pPre, sq, Cmd.tm]

def pFin0 : Cmd := sq [.op (.add rnk fIn), .op (.mov gIn fIn), .op (.inc rC)]

theorem fin0_spec (s : St NR) (h1 : s.reg rnk + s.reg fIn < 2 ^ w) (h2 : s.reg rC + 1 < 2 ^ w) :
    (pFin0.ev x w s).reg rnk = s.reg rnk + s.reg fIn ∧
    (pFin0.ev x w s).reg gIn = s.reg fIn ∧ (pFin0.ev x w s).reg rC = s.reg rC + 1 := by
  simp [pFin0, sq, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]

/-! #### The piece of a position -/

def pRank : Cmd :=
  .ite (.zero rsp) (.op (.mov rrk rnk))
    (.ite (.lt rC rP) (sq [.op (.mov rrk rnk), .op (.add rrk rn1)])
      (.ite (.lt rC rR)
        (.ite (.lt rC rQ) (sq [.op (.mov rrk rC), .op (.sub rrk rP)])
          (sq [.op (.mov rrk rC), .op (.sub rrk rQ), .op (.add rrk rd1)]))
        (sq [.op (.mov rrk rnk), .op (.sub rrk rRP), .op (.add rrk rn1)])))

theorem rank_spec (s : St NR) (h1 : s.reg rnk + s.reg rn1 < 2 ^ w)
    (h2 : s.reg rC + s.reg rd1 < 2 ^ w) :
    (pRank.ev x w s).reg rrk = rankF (s.reg rsp) (s.reg rC) (s.reg rnk) (s.reg rP) (s.reg rQ)
      (s.reg rR) (s.reg rn1) (s.reg rd1) (s.reg rRP) := by
  have h3 : (s.reg rnk + s.reg rn1) % 2 ^ w = s.reg rnk + s.reg rn1 := Nat.mod_eq_of_lt h1
  have h4 : (s.reg rC - s.reg rQ + s.reg rd1) % 2 ^ w = s.reg rC - s.reg rQ + s.reg rd1 :=
    Nat.mod_eq_of_lt (by omega)
  have h5 : (s.reg rnk - s.reg rRP + s.reg rn1) % 2 ^ w = s.reg rnk - s.reg rRP + s.reg rn1 :=
    Nat.mod_eq_of_lt (by omega)
  simp [pRank, sq, rankF, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
    apply_ite St.reg, ite_apply, h3, h4, h5]

def pArc : Cmd :=
  sq [.op (.add rrk rN), .op (.sub rrk rA), .ite (.lt rrk rN) .skip (.op (.sub rrk rN)),
    .ite (.lt rrk rK) (.op (.inc fB)) (.ite (.lt rrk rK2) (.op (.inc fB2)) (.op (.inc fX)))]

theorem arc_spec (s : St NR) (h1 : s.reg rrk + s.reg rN < 2 ^ w) (h2 : 1 < 2 ^ w)
    (hB : s.reg fB = 0) (hX : s.reg fX = 0) (hB2 : s.reg fB2 = 0) :
    (pArc.ev x w s).reg fB = (if arcU (s.reg rrk) (s.reg rN) (s.reg rA) < s.reg rK then 1 else 0) ∧
    (pArc.ev x w s).reg fB2 = (if arcU (s.reg rrk) (s.reg rN) (s.reg rA) < s.reg rK then 0
      else if arcU (s.reg rrk) (s.reg rN) (s.reg rA) < s.reg rK2 then 1 else 0) ∧
    (pArc.ev x w s).reg fX = (if arcU (s.reg rrk) (s.reg rN) (s.reg rA) < s.reg rK then 0
      else if arcU (s.reg rrk) (s.reg rN) (s.reg rA) < s.reg rK2 then 0 else 1) := by
  have h3 : (s.reg rrk + s.reg rN) % 2 ^ w = s.reg rrk + s.reg rN := Nat.mod_eq_of_lt h1
  simp [pArc, sq, arcU, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
    apply_ite St.reg, ite_apply, h3, hB, hX, hB2, Nat.mod_eq_of_lt h2]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all

def pPiece : Cmd :=
  sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2), .ite (.zero fIn) .skip (sq [pRank, pArc])]

theorem rankF_le (sp c rnk P Q R n1 d1 RP : ℕ) :
    rankF sp c rnk P Q R n1 d1 RP ≤ rnk + n1 ∨ rankF sp c rnk P Q R n1 d1 RP ≤ c + d1 := by
  unfold rankF
  split_ifs <;> omega

/-- The arc position of position `c`, from the registers. -/
def uOf (s : St NR) : ℕ :=
  arcU (rankF (s.reg rsp) (s.reg rC) (s.reg rnk) (s.reg rP) (s.reg rQ) (s.reg rR) (s.reg rn1)
    (s.reg rd1) (s.reg rRP)) (s.reg rN) (s.reg rA)

theorem piece_spec (s : St NR) (h1 : s.reg rnk + s.reg rn1 + s.reg rN < 2 ^ w)
    (h2 : s.reg rC + s.reg rd1 + s.reg rN < 2 ^ w) (h3 : 1 < 2 ^ w) :
    (pPiece.ev x w s).reg fB =
      (if s.reg fIn = 0 then 0 else if uOf s < s.reg rK then 1 else 0) ∧
    (pPiece.ev x w s).reg fB2 =
      (if s.reg fIn = 0 then 0 else if uOf s < s.reg rK then 0
        else if uOf s < s.reg rK2 then 1 else 0) ∧
    (pPiece.ev x w s).reg fX =
      (if s.reg fIn = 0 then 0 else if uOf s < s.reg rK then 0
        else if uOf s < s.reg rK2 then 0 else 1) := by
  have hs0 : ∀ q : Reg, q.val ∉ [190, 191, 192] →
      (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s).reg q = s.reg q :=
    fun q h => Cmd.ev_frame _ s q h
  have hz : (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s).reg fB = 0 ∧
      (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s).reg fX = 0 ∧
      (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s).reg fB2 = 0 := by
    simp [sq, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff]
  have e : pPiece.ev x w s =
      if (Cond.zero fIn).eval x
          (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s) = true then
        Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s
      else pArc.ev x w (pRank.ev x w
        (Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s)) := rfl
  rw [e]
  generalize Cmd.ev x w (sq [.op (.clr fB), .op (.clr fX), .op (.clr fB2)]) s = s0 at hs0 hz
  have hfin : s0.reg fIn = s.reg fIn := hs0 _ (by decide)
  by_cases hf : s.reg fIn = 0
  · rw [if_pos (by simp [Cond.eval, hfin, hf])]
    simp [hf, hz]
  · rw [if_neg (by simp [Cond.eval, hfin, hf])]
    have hr := rank_spec (x := x) (w := w) s0
      (by rw [hs0 _ (by decide), hs0 _ (by decide)]; omega)
      (by rw [hs0 _ (by decide), hs0 _ (by decide)]; omega)
    rw [hs0 rsp (by decide), hs0 rC (by decide), hs0 rnk (by decide), hs0 rP (by decide),
      hs0 rQ (by decide), hs0 rR (by decide), hs0 rn1 (by decide), hs0 rd1 (by decide),
      hs0 rRP (by decide)] at hr
    have hf1 : ∀ q : Reg, q.val ∉ [189, 190, 191, 192] →
        (pRank.ev x w s0).reg q = s.reg q := by
      intro q hq
      rw [Cmd.ev_frame _ s0 q (not_mem_of_subset hq (by decide)),
        hs0 q (not_mem_of_subset hq (by decide))]
    have hB : (pRank.ev x w s0).reg fB = 0 := by
      rw [Cmd.ev_frame _ s0 _ (by decide)]; exact hz.1
    have hX : (pRank.ev x w s0).reg fX = 0 := by
      rw [Cmd.ev_frame _ s0 _ (by decide)]; exact hz.2.1
    have hB2 : (pRank.ev x w s0).reg fB2 = 0 := by
      rw [Cmd.ev_frame _ s0 _ (by decide)]; exact hz.2.2
    obtain ⟨a1, a2, a3⟩ := arc_spec (x := x) (w := w) (pRank.ev x w s0)
      (by
        rw [hr, hf1 rN (by decide)]
        have := rankF_le (s.reg rsp) (s.reg rC) (s.reg rnk) (s.reg rP) (s.reg rQ) (s.reg rR)
          (s.reg rn1) (s.reg rd1) (s.reg rRP)
        omega) h3 hB hX hB2
    rw [hr, hf1 rN (by decide), hf1 rA (by decide), hf1 rK (by decide)] at a1
    rw [hr, hf1 rN (by decide), hf1 rA (by decide), hf1 rK (by decide),
      hf1 rK2 (by decide)] at a2 a3
    rw [a1, a2, a3]
    simp only [if_neg hf]
    exact ⟨rfl, rfl, rfl⟩

theorem piece_tm (s : St NR) : pPiece.tm x w s ≤ 40 := by
  simp [pPiece, pRank, pArc, sq, Cmd.tm]

/-! #### Which stream gives the state at the cut -/

def pDiff : Cmd :=
  sq [.op (.mov tB gB), .op (.add tB fB), .op (.mov tX gX), .op (.add tX fX),
    .op (.mov tB2 gB2), .op (.add tB2 fB2)]

def pSel : Cmd :=
  sq [.op (.clr rsel),
    .ite (.zero gIn) (.ite (.zero fIn) .skip (.op (.inc rsel)))
      (.ite (.zero fIn) (.op (.inc rsel))
        (.ite (.odd tB) (sq [.op (.inc rsel), .op (.inc rsel)])
          (.ite (.odd tX) (sq [.op (.inc rsel), .op (.inc rsel)])
            (.ite (.odd tB2) (sq [.op (.inc rsel), .op (.inc rsel)]) .skip))))]

def pDS : Cmd := sq [pDiff, pSel]

/-- `0`: no state needed; `1`: the state comes from the `σ`-stream; `2`: from the
`τ`-stream. -/
def selF (gIn fIn tB tX tB2 : ℕ) : ℕ :=
  if gIn = 0 then (if fIn = 0 then 0 else 1)
  else if fIn = 0 then 1
  else if tB % 2 = 1 then 2 else if tX % 2 = 1 then 2 else if tB2 % 2 = 1 then 2 else 0

theorem ds_spec (s : St NR) (h2 : 2 < 2 ^ w) (hgB : s.reg gB ≤ 1) (hfB : s.reg fB ≤ 1)
    (hgX : s.reg gX ≤ 1) (hfX : s.reg fX ≤ 1) (hgB2 : s.reg gB2 ≤ 1) (hfB2 : s.reg fB2 ≤ 1) :
    (pDS.ev x w s).reg rsel = selF (s.reg gIn) (s.reg fIn) (s.reg gB + s.reg fB)
      (s.reg gX + s.reg fX) (s.reg gB2 + s.reg fB2) ∧
    (pDS.ev x w s).reg tB = s.reg gB + s.reg fB ∧
    (pDS.ev x w s).reg tB2 = s.reg gB2 + s.reg fB2 := by
  have m1 : (s.reg gB + s.reg fB) % 2 ^ w = s.reg gB + s.reg fB := Nat.mod_eq_of_lt (by omega)
  have m2 : (s.reg gX + s.reg fX) % 2 ^ w = s.reg gX + s.reg fX := Nat.mod_eq_of_lt (by omega)
  have m3 : (s.reg gB2 + s.reg fB2) % 2 ^ w = s.reg gB2 + s.reg fB2 :=
    Nat.mod_eq_of_lt (by omega)
  have m4 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have m5 : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt h2
  simp [pDS, pDiff, pSel, sq, selF, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
    apply_ite St.reg, ite_apply, m1, m2, m3, m4, m5]

theorem ds_tm (s : St NR) : pDS.tm x w s ≤ 40 := by
  simp [pDS, pDiff, pSel, sq, Cmd.tm]

/-! #### Fetching the state -/

def pPop : Cmd :=
  .ite (.zero rsel) .skip
    (.ite (.odd rsel) (popD rsS rst rU e0) (sq [popD rsT rst rU e0, .op (.inc (rg 109))]))

theorem pop0 (s : St NR) (h : s.reg rsel = 0) : pPop.ev x w s = s := by
  simp [pPop, Cmd.ev, Cond.eval, h]

theorem pop1 (s : St NR) (h : s.reg rsel = 1) (hS : s.reg rsS < 2 ^ w) :
    (pPop.ev x w s).reg rst = s.reg rsS % 2 ^ s.reg e0 ∧
    (pPop.ev x w s).reg rsS = s.reg rsS / 2 ^ s.reg e0 ∧
    (pPop.ev x w s).reg rsT = s.reg rsT ∧ (pPop.ev x w s).reg (rg 109) = s.reg (rg 109) := by
  simp [pPop, popD, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff, h,
    pop_val _ _ hS]

theorem pop2 (s : St NR) (h : s.reg rsel = 2) (hT : s.reg rsT < 2 ^ w)
    (h9 : s.reg (rg 109) + 1 < 2 ^ w) :
    (pPop.ev x w s).reg rst = s.reg rsT % 2 ^ s.reg e0 ∧
    (pPop.ev x w s).reg rsT = s.reg rsT / 2 ^ s.reg e0 ∧
    (pPop.ev x w s).reg rsS = s.reg rsS ∧
    (pPop.ev x w s).reg (rg 109) = s.reg (rg 109) + 1 := by
  simp [pPop, popD, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff, h,
    pop_val _ _ hT, Nat.mod_eq_of_lt h9]

theorem pop_tm (s : St NR) : pPop.tm x w s ≤ 12 * s.reg e0 + 40 := by
  simp [pPop, popD, sq, Cmd.tm, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff]
  omega

/-! #### Appending to the codes of the two arcs -/

def pPushB : Cmd :=
  .ite (.odd tB)
    (sq [.op (.mov rU rC), .shl rU shB, .op (.add (rg 105) rU), .op (.add shB e1),
      .op (.mov rU rst), .shl rU shBs, .op (.add (rg 106) rU), .op (.add shBs e0)])
    .skip

theorem pushB_no (s : St NR) (h : s.reg tB % 2 ≠ 1) : pPushB.ev x w s = s := by
  simp [pPushB, Cmd.ev, Cond.eval, h]

theorem pushB_yes (s : St NR) (h : s.reg tB % 2 = 1)
    (h1 : s.reg (rg 105) + s.reg rC * 2 ^ s.reg shB < 2 ^ w)
    (h2 : s.reg shB + s.reg e1 < 2 ^ w)
    (h3 : s.reg (rg 106) + s.reg rst * 2 ^ s.reg shBs < 2 ^ w)
    (h4 : s.reg shBs + s.reg e0 < 2 ^ w) :
    (pPushB.ev x w s).reg (rg 105) = s.reg (rg 105) + s.reg rC * 2 ^ s.reg shB ∧
    (pPushB.ev x w s).reg shB = s.reg shB + s.reg e1 ∧
    (pPushB.ev x w s).reg (rg 106) = s.reg (rg 106) + s.reg rst * 2 ^ s.reg shBs ∧
    (pPushB.ev x w s).reg shBs = s.reg shBs + s.reg e0 := by
  have m1 : s.reg rC * 2 ^ s.reg shB % 2 ^ w = s.reg rC * 2 ^ s.reg shB :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : s.reg rst * 2 ^ s.reg shBs % 2 ^ w = s.reg rst * 2 ^ s.reg shBs :=
    Nat.mod_eq_of_lt (by omega)
  simp [pPushB, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff, h, m1, m3,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

theorem pushB_tm (s : St NR) : pPushB.tm x w s ≤ 3 * s.reg shB + 3 * s.reg shBs + 20 := by
  simp [pPushB, sq, Cmd.tm, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff]
  omega

def pPushB2 : Cmd :=
  .ite (.odd tB2)
    (sq [.op (.mov rU rC), .shl rU shB2, .op (.add (rg 107) rU), .op (.add shB2 e1),
      .op (.mov rU rst), .shl rU shB2s, .op (.add (rg 108) rU), .op (.add shB2s e0)])
    .skip

theorem pushB2_no (s : St NR) (h : s.reg tB2 % 2 ≠ 1) : pPushB2.ev x w s = s := by
  simp [pPushB2, Cmd.ev, Cond.eval, h]

theorem pushB2_yes (s : St NR) (h : s.reg tB2 % 2 = 1)
    (h1 : s.reg (rg 107) + s.reg rC * 2 ^ s.reg shB2 < 2 ^ w)
    (h2 : s.reg shB2 + s.reg e1 < 2 ^ w)
    (h3 : s.reg (rg 108) + s.reg rst * 2 ^ s.reg shB2s < 2 ^ w)
    (h4 : s.reg shB2s + s.reg e0 < 2 ^ w) :
    (pPushB2.ev x w s).reg (rg 107) = s.reg (rg 107) + s.reg rC * 2 ^ s.reg shB2 ∧
    (pPushB2.ev x w s).reg shB2 = s.reg shB2 + s.reg e1 ∧
    (pPushB2.ev x w s).reg (rg 108) = s.reg (rg 108) + s.reg rst * 2 ^ s.reg shB2s ∧
    (pPushB2.ev x w s).reg shB2s = s.reg shB2s + s.reg e0 := by
  have m1 : s.reg rC * 2 ^ s.reg shB2 % 2 ^ w = s.reg rC * 2 ^ s.reg shB2 :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : s.reg rst * 2 ^ s.reg shB2s % 2 ^ w = s.reg rst * 2 ^ s.reg shB2s :=
    Nat.mod_eq_of_lt (by omega)
  simp [pPushB2, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff, h, m1, m3,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

theorem pushB2_tm (s : St NR) : pPushB2.tm x w s ≤ 3 * s.reg shB2 + 3 * s.reg shB2s + 20 := by
  simp [pPushB2, sq, Cmd.tm, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff]
  omega

/-! #### The pivot and the end of an iteration -/

def pPiv : Cmd :=
  sq [.ite (.zero fX) .skip (sq [.op (.mov (rg 102) rC), .op (.mov (rg 103) rst)]),
    .ite (.zero gX) .skip (.op (.mov (rg 104) rst))]

theorem piv_spec (s : St NR) :
    (pPiv.ev x w s).reg (rg 102) = (if s.reg fX = 0 then s.reg (rg 102) else s.reg rC) ∧
    (pPiv.ev x w s).reg (rg 103) = (if s.reg fX = 0 then s.reg (rg 103) else s.reg rst) ∧
    (pPiv.ev x w s).reg (rg 104) = (if s.reg gX = 0 then s.reg (rg 104) else s.reg rst) := by
  simp [pPiv, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff, apply_ite St.reg,
    ite_apply]

theorem piv_tm (s : St NR) : pPiv.tm x w s ≤ 10 := by
  simp [pPiv, sq, Cmd.tm]

def pFin : Cmd :=
  sq [.op (.add rnk fIn), .op (.mov gIn fIn), .op (.mov gB fB), .op (.mov gX fX),
    .op (.mov gB2 fB2), .op (.inc rC)]

theorem fin_spec (s : St NR) (h1 : s.reg rnk + s.reg fIn < 2 ^ w) (h2 : s.reg rC + 1 < 2 ^ w) :
    (pFin.ev x w s).reg rnk = s.reg rnk + s.reg fIn ∧
    (pFin.ev x w s).reg gIn = s.reg fIn ∧ (pFin.ev x w s).reg gB = s.reg fB ∧
    (pFin.ev x w s).reg gX = s.reg fX ∧ (pFin.ev x w s).reg gB2 = s.reg fB2 ∧
    (pFin.ev x w s).reg rC = s.reg rC + 1 := by
  simp [pFin, sq, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]

end phases

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### Mathematics of one step of the scans -/

theorem ind_le (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind; split_ifs <;> omega

theorem ind_succ_mem (T : Finset ℕ) (k : ℕ) : ind (k + 1 ≠ 0 ∧ k + 1 - 1 ∈ T) = ind (k ∈ T) := by
  simp [ind]

theorem ind_succ_eq (xv k : ℕ) : ind (k + 1 ≠ 0 ∧ k + 1 - 1 = xv) = ind (k = xv) := by
  simp [ind]

theorem bdy_iff (T : Finset ℕ) (k : ℕ) :
    bdy T k = true ↔ (ind (k ≠ 0 ∧ k - 1 ∈ T) + ind (k ∈ T)) % 2 = 1 := by
  unfold bdy ind
  by_cases h1 : (k ≠ 0 ∧ k - 1 ∈ T) <;> by_cases h2 : k ∈ T <;> simp [h1, h2]

theorem bdy_iff' (T : Finset ℕ) (k : ℕ) :
    bdy T k = true ↔ ¬ ((k ≠ 0 ∧ k - 1 ∈ T) ↔ k ∈ T) := by
  unfold bdy
  by_cases h1 : (k ≠ 0 ∧ k - 1 ∈ T) <;> by_cases h2 : k ∈ T <;> simp [h1, h2]

theorem div_step (V B : ℕ) (p : ℕ → Bool) (k : ℕ) :
    V / B ^ cnt p (k + 1) = if p k = true then V / B ^ cnt p k / B else V / B ^ cnt p k := by
  rw [cnt_succ]
  split_ifs with h
  · rw [Nat.div_div_eq_div_mul, pow_succ]
  · simp

theorem adv_math (b : ℕ) (S : Finset ℕ) (E0 : ℕ)
    (hE0 : E0 = Nat.ofDigits (2 ^ (b + 1)) ((List.range (2 ^ (b + 1))).filter (bdy S)))
    (hne : (List.range (2 ^ (b + 1))).filter (bdy S) ≠ []) (k : ℕ) (hk : k < 2 ^ (b + 1)) :
    (if E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k % 2 ^ (b + 1) = k then
        (if ind (k ≠ 0 ∧ k - 1 ∈ S) = 0 then 1 else 0)
      else ind (k ≠ 0 ∧ k - 1 ∈ S)) = ind (k ∈ S) ∧
    (if E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k % 2 ^ (b + 1) = k then
        E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k / 2 ^ (b + 1)
      else E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k) =
      E0 / (2 ^ (b + 1)) ^ cnt (bdy S) (k + 1) := by
  have hpk := peek_digit (2 ^ (b + 1)) (bdy S) hk le_rfl hne
  rw [← hE0] at hpk
  rw [div_step]
  by_cases hb : bdy S k = true
  · rw [if_pos (hpk.2 hb), if_pos (hpk.2 hb), if_pos hb]
    refine ⟨?_, rfl⟩
    revert hb; unfold bdy ind
    by_cases h1 : (k ≠ 0 ∧ k - 1 ∈ S) <;> by_cases h2 : k ∈ S <;> simp [h1, h2]
  · rw [if_neg (fun h => hb (hpk.1 h)), if_neg (fun h => hb (hpk.1 h)), if_neg hb]
    refine ⟨?_, rfl⟩
    revert hb; unfold bdy ind
    by_cases h1 : (k ≠ 0 ∧ k - 1 ∈ S) <;> by_cases h2 : k ∈ S <;> simp [h1, h2]

/-- Exactly one of: outside the set, in the first arc, the pivot, in the second arc. -/
def Excl (I B X D : Prop) : Prop :=
  (¬ I ∧ ¬ B ∧ ¬ X ∧ ¬ D) ∨ (I ∧ B ∧ ¬ X ∧ ¬ D) ∨ (I ∧ ¬ B ∧ X ∧ ¬ D) ∨ (I ∧ ¬ B ∧ ¬ X ∧ D)

section pieces

variable {S SB SB2 : Finset ℕ} {xv N a k sp P Q R n1 d1 RP : ℕ}

theorem piece_excl (h : Pieces S SB SB2 xv N a k sp P Q R n1 d1 RP) (p : ℕ) :
    Excl (p ∈ S) (p ∈ SB) (p = xv) (p ∈ SB2) := by
  have h1 := h.hB p
  have h2 := h.hX p
  have h3 := h.hB2 p
  generalize arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a = u at h1 h2 h3
  unfold Excl
  by_cases hS : p ∈ S
  · rcases Nat.lt_or_ge u k with hu | hu
    · right; left
      exact ⟨hS, h1.2 ⟨hS, hu⟩, fun hx => by have := (h2.1 hx).2; omega,
        fun hd => by have := (h3.1 hd).2; omega⟩
    · rcases Nat.lt_or_ge u (2 * k) with hu2 | hu2
      · right; right; right
        exact ⟨hS, fun hb => by have := (h1.1 hb).2; omega,
          fun hx => by have := (h2.1 hx).2; omega, h3.2 ⟨hS, hu, hu2⟩⟩
      · right; right; left
        exact ⟨hS, fun hb => by have := (h1.1 hb).2; omega, h2.2 ⟨hS, hu2⟩,
          fun hd => by have := (h3.1 hd).2; omega⟩
  · left
    exact ⟨hS, fun hb => hS (h1.1 hb).1, fun hx => hS (h2.1 hx).1, fun hd => hS (h3.1 hd).1⟩

theorem prev_excl (h : Pieces S SB SB2 xv N a k sp P Q R n1 d1 RP) (c : ℕ) :
    Excl (c ≠ 0 ∧ c - 1 ∈ S) (c ≠ 0 ∧ c - 1 ∈ SB) (c ≠ 0 ∧ c - 1 = xv) (c ≠ 0 ∧ c - 1 ∈ SB2) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · have := piece_excl h (c - 1)
    unfold Excl at *
    simp only [ne_eq, hc, not_false_eq_true, true_and]
    exact this

theorem flags_math (h : Pieces S SB SB2 xv N a k sp P Q R n1 d1 RP) (p : ℕ) :
    (if ind (p ∈ S) = 0 then 0
      else if arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < k then 1 else 0) =
        ind (p ∈ SB) ∧
    (if ind (p ∈ S) = 0 then 0
      else if arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < k then 0
      else if arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < 2 * k then 1 else 0) =
        ind (p ∈ SB2) ∧
    (if ind (p ∈ S) = 0 then 0
      else if arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < k then 0
      else if arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a < 2 * k then 0 else 1) =
        ind (p = xv) := by
  have h1 := h.hB p
  have h2 := h.hX p
  have h3 := h.hB2 p
  generalize arcU (rankF sp p (rankIn S p) P Q R n1 d1 RP) N a = u at h1 h2 h3 ⊢
  by_cases hS : p ∈ S
  · have e1 : p ∈ SB ↔ u < k := by rw [h1]; exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩
    have e2 : p = xv ↔ 2 * k ≤ u := by rw [h2]; exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩
    have e3 : p ∈ SB2 ↔ k ≤ u ∧ u < 2 * k := by rw [h3]; exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩
    have iS : ind (p ∈ S) = 1 := if_pos hS
    by_cases hu : u < k
    · have n2 : ¬ p = xv := by rw [e2]; omega
      have n3 : ¬ p ∈ SB2 := by rw [e3]; omega
      have i1 : ind (p ∈ SB) = 1 := if_pos (e1.2 hu)
      have i2 : ind (p ∈ SB2) = 0 := if_neg n3
      have i3 : ind (p = xv) = 0 := if_neg n2
      rw [iS, i1, i2, i3]
      simp [hu]
    · by_cases hu2 : u < 2 * k
      · have n1 : ¬ p ∈ SB := by rw [e1]; exact hu
        have n2 : ¬ p = xv := by rw [e2]; omega
        have i1 : ind (p ∈ SB) = 0 := if_neg n1
        have i2 : ind (p ∈ SB2) = 1 := if_pos (e3.2 ⟨by omega, hu2⟩)
        have i3 : ind (p = xv) = 0 := if_neg n2
        rw [iS, i1, i2, i3]
        simp [hu, hu2]
      · have n1 : ¬ p ∈ SB := by rw [e1]; exact hu
        have n3 : ¬ p ∈ SB2 := by rw [e3]; omega
        have i1 : ind (p ∈ SB) = 0 := if_neg n1
        have i2 : ind (p ∈ SB2) = 0 := if_neg n3
        have i3 : ind (p = xv) = 1 := if_pos (e2.2 (by omega))
        rw [iS, i1, i2, i3]
        simp [hu, hu2]
  · have n1 : ¬ p ∈ SB := fun hb => hS (h1.1 hb).1
    have n2 : ¬ p = xv := fun hx => hS (h2.1 hx).1
    have n3 : ¬ p ∈ SB2 := fun hd => hS (h3.1 hd).1
    have iS : ind (p ∈ S) = 0 := if_neg hS
    have i1 : ind (p ∈ SB) = 0 := if_neg n1
    have i2 : ind (p ∈ SB2) = 0 := if_neg n3
    have i3 : ind (p = xv) = 0 := if_neg n2
    rw [iS, i1, i2, i3]
    simp

end pieces

def exclB (i b x d : Bool) : Bool :=
  (!i && !b && !x && !d) || (i && b && !x && !d) || (i && !b && x && !d) || (i && !b && !x && d)

def jB (b1 x1 d1 b2 x2 d2 : Bool) : Bool :=
  (b1 && x2) || (x1 && b2) || ((b1 || x1) && d2) || (d1 && (b2 || x2))

theorem cut_bool : ∀ (i1 b1 x1 d1 i2 b2 x2 d2 : Bool), exclB i1 b1 x1 d1 = true →
    exclB i2 b2 x2 d2 = true → (x1 && x2) = false →
    (jB b1 x1 d1 b2 x2 d2 = true → i1 = i2) ∧
    (b1 ≠ b2 → jB b1 x1 d1 b2 x2 d2 = true ∨ i1 ≠ i2) ∧
    (d1 ≠ d2 → jB b1 x1 d1 b2 x2 d2 = true ∨ i1 ≠ i2) ∧
    (x2 = true → jB b1 x1 d1 b2 x2 d2 = true ∨ i1 ≠ i2) ∧
    (x1 = true → jB b1 x1 d1 b2 x2 d2 = true ∨ i1 ≠ i2) ∧
    selF (cond i1 1 0) (cond i2 1 0) (cond b1 1 0 + cond b2 1 0) (cond x1 1 0 + cond x2 1 0)
        (cond d1 1 0 + cond d2 1 0) =
      (if jB b1 x1 d1 b2 x2 d2 = true then 2 else if i1 ≠ i2 then 1 else 0) := by
  decide

theorem excl_bool {I B X D : Prop} [Decidable I] [Decidable B] [Decidable X] [Decidable D]
    (h : Excl I B X D) : exclB (decide I) (decide B) (decide X) (decide D) = true := by
  unfold Excl at h
  rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    simp [exclB, a1, a2, a3, a4]

theorem ind_eq_cond (P : Prop) [Decidable P] : ind P = cond (decide P) 1 0 := by
  unfold ind
  by_cases h : P <;> simp [h]

section pieces2

variable {S SB SB2 : Finset ℕ} {xv N a k sp P Q R n1 d1 RP : ℕ}

theorem cut_facts (h : Pieces S SB SB2 xv N a k sp P Q R n1 d1 RP) (c : ℕ) :
    (isJ SB SB2 xv c = true → ¬ bdy S c = true) ∧
    (bdy SB c = true → isJ SB SB2 xv c = true ∨ bdy S c = true) ∧
    (bdy SB2 c = true → isJ SB SB2 xv c = true ∨ bdy S c = true) ∧
    (c = xv → isJ SB SB2 xv c = true ∨ bdy S c = true) ∧
    (c ≠ 0 ∧ c - 1 = xv → isJ SB SB2 xv c = true ∨ bdy S c = true) ∧
    selF (ind (c ≠ 0 ∧ c - 1 ∈ S)) (ind (c ∈ S)) (ind (c ≠ 0 ∧ c - 1 ∈ SB) + ind (c ∈ SB))
        (ind (c ≠ 0 ∧ c - 1 = xv) + ind (c = xv)) (ind (c ≠ 0 ∧ c - 1 ∈ SB2) + ind (c ∈ SB2)) =
      (if isJ SB SB2 xv c = true then 2 else if bdy S c = true then 1 else 0) := by
  have hx : (decide (c ≠ 0 ∧ c - 1 = xv) && decide (c = xv)) = false := by
    by_cases h1 : (c ≠ 0 ∧ c - 1 = xv)
    · have h2 : ¬ c = xv := by omega
      simp [h2]
    · simp [h1]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cut_bool _ _ _ _ _ _ _ _ (excl_bool (prev_excl h c))
    (excl_bool (piece_excl h c)) hx
  have hJ : jB (decide (c ≠ 0 ∧ c - 1 ∈ SB)) (decide (c ≠ 0 ∧ c - 1 = xv))
      (decide (c ≠ 0 ∧ c - 1 ∈ SB2)) (decide (c ∈ SB)) (decide (c = xv)) (decide (c ∈ SB2)) =
      isJ SB SB2 xv c := by
    rw [Bool.eq_iff_iff]
    by_cases hz : c = 0
    · simp [jB, isJ, hz]
    · simp only [jB, isJ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, hz,
        not_false_eq_true, true_and, or_assoc]
  have hbd : ∀ T : Finset ℕ, bdy T c = true ↔ decide (c ≠ 0 ∧ c - 1 ∈ T) ≠ decide (c ∈ T) := by
    intro T; unfold bdy; simp
  rw [hJ] at c1 c2 c3 c4 c5 c6
  rw [← hbd S] at c2 c3 c4 c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hj
    rw [hbd S]
    exact fun hn => hn (c1 hj)
  · intro hb
    exact c2 ((hbd SB).1 hb)
  · intro hb
    exact c3 ((hbd SB2).1 hb)
  · intro hx
    exact c4 (by simpa using hx)
  · intro hx
    exact c5 (by simpa using hx)
  · rw [ind_eq_cond, ind_eq_cond, ind_eq_cond, ind_eq_cond, ind_eq_cond, ind_eq_cond,
      ind_eq_cond, ind_eq_cond, c6]
    by_cases hj : isJ SB SB2 xv c = true
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj]
      by_cases hb : bdy S c = true
      · rw [if_pos hb, if_pos ((hbd S).1 hb)]
      · rw [if_neg hb, if_neg (fun h => hb ((hbd S).2 h))]

end pieces2

theorem push_math (e : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (k : ℕ) (hp : p k = true) :
    acc (2 ^ e) g p k + g k * 2 ^ (e * cnt p k) = acc (2 ^ e) g p (k + 1) ∧
      e * cnt p k + e = e * cnt p (k + 1) := by
  rw [acc_succ, if_pos hp, cnt_succ, if_pos hp, ← pow_mul]
  constructor <;> ring

theorem nopush_math (B : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (k : ℕ) (hp : ¬ p k = true) :
    acc B g p (k + 1) = acc B g p k ∧ cnt p (k + 1) = cnt p k := by
  rw [acc_succ, if_neg hp, cnt_succ, if_neg hp]
  exact ⟨rfl, rfl⟩

theorem acc_lt_w (e w : ℕ) (g : ℕ → ℕ) (p : ℕ → Bool) (k : ℕ) (he : 1 ≤ e)
    (hg : ∀ i, i < k → g i < 2 ^ e) (hc : cnt p k ≤ 128) (hw : e * 128 < w) :
    acc (2 ^ e) g p k < 2 ^ w := by
  have h1 := acc_lt (2 ^ e) g p k (Nat.one_lt_two_pow (by omega)) hg
  have h2 : (2 ^ e) ^ cnt p k ≤ 2 ^ w := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  omega

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

section prepass

variable {x : List Bool} {w : ℕ}

/-! ### Initialisation -/

def pInit : Cmd :=
  sq [.op (.mov e0 (rg 1)), .op (.mov e1 (rg 1)), .op (.inc e1),
    .op (.clr rEn), .op (.inc rEn), .shl rEn e1,
    .op (.mov rU (rg 5)), .op (.dec rU),
    .op (.clr rK), .op (.inc rK), .shl rK rU, .op (.dec rK),
    .op (.mov rK2 rK), .op (.add rK2 rK),
    .op (.mov rN rK2), .op (.inc rN),
    .op (.mov rM3 rK), .op (.inc rM3), .op (.inc rM3), .op (.inc rM3),
    .op (.mov rM1 rK), .op (.inc rM1),
    .op (.mov rA (rg 100)), .op (.inc rA), .ite (.lt rA rN) .skip (.op (.clr rA)),
    .op (.clr r64), .op (.inc r64), .op (.add r64 r64), .op (.add r64 r64), .op (.add r64 r64),
    .op (.add r64 r64), .op (.add r64 r64), .op (.add r64 r64),
    .op (.mov rsE (rg 65)), .op (.clr gIn), .op (.clr rnk), .op (.clr rC),
    .op (.clr rcs), .op (.clr rnR), .op (.clr rfd), .op (.clr rP), .op (.clr rR),
    .op (.clr rgf), .op (.clr rG1), .op (.clr rrG)]

theorem init_spec (s : St NR) (b j q : ℕ) (h1 : s.reg (rg 1) = b) (h5 : s.reg (rg 5) = j + 2)
    (h100 : s.reg (rg 100) = q) (hE : 2 ^ (b + 1) + b + 1 < 2 ^ w)
    (hK : 2 * 2 ^ (j + 1) + 64 < 2 ^ w) (hq : q + 1 < 2 ^ w) :
    (pInit.ev x w s).reg e0 = b ∧ (pInit.ev x w s).reg e1 = b + 1 ∧
    (pInit.ev x w s).reg rEn = 2 ^ (b + 1) ∧ (pInit.ev x w s).reg rK = 2 ^ (j + 1) - 1 ∧
    (pInit.ev x w s).reg rK2 = 2 * (2 ^ (j + 1) - 1) ∧
    (pInit.ev x w s).reg rN = 2 * (2 ^ (j + 1) - 1) + 1 ∧
    (pInit.ev x w s).reg rM3 = 2 ^ (j + 1) - 1 + 3 ∧
    (pInit.ev x w s).reg rM1 = 2 ^ (j + 1) - 1 + 1 ∧
    (pInit.ev x w s).reg rA = (if q + 1 < 2 * (2 ^ (j + 1) - 1) + 1 then q + 1 else 0) ∧
    (pInit.ev x w s).reg r64 = 64 ∧ (pInit.ev x w s).reg rsE = s.reg (rg 65) ∧
    (pInit.ev x w s).reg gIn = 0 ∧ (pInit.ev x w s).reg rnk = 0 ∧
    (pInit.ev x w s).reg rC = 0 ∧ preOf (pInit.ev x w s) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have h5' : s.reg (rg 5) - 1 = j + 1 := by omega
  have hpos : 0 < 2 ^ (j + 1) := by positivity
  have hposb : 0 < 2 ^ (b + 1) := by positivity
  have m1 : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have m3 : 2 ^ (b + 1) % 2 ^ w = 2 ^ (b + 1) := Nat.mod_eq_of_lt (by omega)
  have m4 : 2 ^ (j + 1) % 2 ^ w = 2 ^ (j + 1) := Nat.mod_eq_of_lt (by omega)
  have m5 : (2 ^ (j + 1) - 1 + (2 ^ (j + 1) - 1)) % 2 ^ w = 2 * (2 ^ (j + 1) - 1) :=
    by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have m6 : (2 * (2 ^ (j + 1) - 1) + 1) % 2 ^ w = 2 * (2 ^ (j + 1) - 1) + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have m7 : (2 ^ (j + 1) - 1 + 1) % 2 ^ w = 2 ^ (j + 1) - 1 + 1 := Nat.mod_eq_of_lt (by omega)
  have m8 : (2 ^ (j + 1) - 1 + 1 + 1) % 2 ^ w = 2 ^ (j + 1) - 1 + 1 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have m9 : (2 ^ (j + 1) - 1 + 1 + 1 + 1) % 2 ^ w = 2 ^ (j + 1) - 1 + 3 :=
    Nat.mod_eq_of_lt (by omega)
  have m10 : (q + 1) % 2 ^ w = q + 1 := Nat.mod_eq_of_lt hq
  have n2 : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by omega)
  have n4 : 4 % 2 ^ w = 4 := Nat.mod_eq_of_lt (by omega)
  have n8 : 8 % 2 ^ w = 8 := Nat.mod_eq_of_lt (by omega)
  have n16 : 16 % 2 ^ w = 16 := Nat.mod_eq_of_lt (by omega)
  have n32 : 32 % 2 ^ w = 32 := Nat.mod_eq_of_lt (by omega)
  have n64 : 64 % 2 ^ w = 64 := Nat.mod_eq_of_lt (by omega)
  simp [pInit, sq, preOf, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
    apply_ite St.reg, ite_apply, h1, h5', h100, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10,
    n2, n4, n8, n16, n32, n64]

theorem init_tm (s : St NR) (b j : ℕ) (h1 : s.reg (rg 1) = b) (h5 : s.reg (rg 5) = j + 2)
    (hE : b + 1 < 2 ^ w) : pInit.tm x w s ≤ 3 * (b + 1) + 3 * (j + 1) + 60 := by
  have h5' : s.reg (rg 5) - 1 = j + 1 := by omega
  have m1 : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt hE
  simp [pInit, sq, Cmd.tm, Cmd.ev, ROp.toOp, Op.sem, setReg, rg_eq_iff, h1, h5', m1]
  omega

/-! ### Between the two scans -/

def pMid : Cmd :=
  sq [.op (.clr rsp),
    .ite (.lt rnR r64) .skip (.ite (.lt r64 rnR) .skip (.ite (.zero rfd) .skip (.op (.inc rsp)))),
    .op (.mov rRP rR), .op (.sub rRP rP),
    .op (.mov rU rrG), .ite (.lt rR rG1) (.op (.sub rU rRP)) .skip,
    .op (.mov rn1 rM1), .op (.sub rn1 rU),
    .op (.mov rQ rP), .op (.add rQ rn1),
    .op (.mov rd1 rN), .op (.sub rd1 rRP), .op (.add rd1 rn1),
    .op (.mov rsE (rg 65)), .op (.mov rsS (rg 66)), .op (.mov rsT (rg 101)),
    .op (.clr gIn), .op (.clr gB), .op (.clr gX), .op (.clr gB2), .op (.clr rnk), .op (.clr rC),
    .op (.clr (rg 102)), .op (.clr (rg 103)), .op (.clr (rg 104)), .op (.clr (rg 105)),
    .op (.clr (rg 106)), .op (.clr (rg 107)), .op (.clr (rg 108)), .op (.clr (rg 109)),
    .op (.clr shB), .op (.clr shBs), .op (.clr shB2), .op (.clr shB2s)]

/-- The value of `n₁` computed from the pre-pass data. -/
def n1Of (s : St NR) : ℕ :=
  s.reg rM1 - (s.reg rrG - (if s.reg rR < s.reg rG1 then s.reg rR - s.reg rP else 0))

theorem mid_spec (s : St NR) (h64 : s.reg r64 = 64) (hfd : s.reg rfd = 0 ∨ s.reg rfd = 1)
    (hb1 : s.reg rP + s.reg rM1 < 2 ^ w) (hb2 : s.reg rN + s.reg rM1 < 2 ^ w)
    (h1w : 1 < 2 ^ w) :
    (pMid.ev x w s).reg rsp = (if s.reg rnR = 64 ∧ s.reg rfd = 1 then 1 else 0) ∧
    (pMid.ev x w s).reg rn1 = n1Of s ∧ (pMid.ev x w s).reg rQ = s.reg rP + n1Of s ∧
    (pMid.ev x w s).reg rd1 = n1Of s + (s.reg rN - (s.reg rR - s.reg rP)) ∧
    (pMid.ev x w s).reg rRP = s.reg rR - s.reg rP ∧
    (pMid.ev x w s).reg rsE = s.reg (rg 65) ∧ (pMid.ev x w s).reg rsS = s.reg (rg 66) ∧
    (pMid.ev x w s).reg rsT = s.reg (rg 101) ∧
    (pMid.ev x w s).reg gIn = 0 ∧ (pMid.ev x w s).reg gB = 0 ∧ (pMid.ev x w s).reg gX = 0 ∧
    (pMid.ev x w s).reg gB2 = 0 ∧ (pMid.ev x w s).reg rnk = 0 ∧ (pMid.ev x w s).reg rC = 0 ∧
    (pMid.ev x w s).reg (rg 102) = 0 ∧ (pMid.ev x w s).reg (rg 103) = 0 ∧
    (pMid.ev x w s).reg (rg 104) = 0 ∧ (pMid.ev x w s).reg (rg 105) = 0 ∧
    (pMid.ev x w s).reg (rg 106) = 0 ∧ (pMid.ev x w s).reg (rg 107) = 0 ∧
    (pMid.ev x w s).reg (rg 108) = 0 ∧ (pMid.ev x w s).reg (rg 109) = 0 ∧
    (pMid.ev x w s).reg shB = 0 ∧ (pMid.ev x w s).reg shBs = 0 ∧
    (pMid.ev x w s).reg shB2 = 0 ∧ (pMid.ev x w s).reg shB2s = 0 := by
  have hsp : (if s.reg rnR < 64 then 0 else if 64 < s.reg rnR then 0
      else if s.reg rfd = 0 then 0 else 1) = (if s.reg rnR = 64 ∧ s.reg rfd = 1 then 1 else 0) := by
    split_ifs <;> omega
  have m2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt h1w
  unfold n1Of
  by_cases hc : s.reg rR < s.reg rG1
  · have m3 : (s.reg rP + (s.reg rM1 - (s.reg rrG - (s.reg rR - s.reg rP)))) % 2 ^ w =
        s.reg rP + (s.reg rM1 - (s.reg rrG - (s.reg rR - s.reg rP))) :=
      Nat.mod_eq_of_lt (by omega)
    have m4 : (s.reg rN - (s.reg rR - s.reg rP) +
        (s.reg rM1 - (s.reg rrG - (s.reg rR - s.reg rP)))) % 2 ^ w =
        s.reg rM1 - (s.reg rrG - (s.reg rR - s.reg rP)) + (s.reg rN - (s.reg rR - s.reg rP)) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [pMid, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
      apply_ite St.reg, ite_apply, h64, hc, m2, m3, m4]
    exact hsp
  · have m3 : (s.reg rP + (s.reg rM1 - s.reg rrG)) % 2 ^ w = s.reg rP + (s.reg rM1 - s.reg rrG) :=
      Nat.mod_eq_of_lt (by omega)
    have m4 : (s.reg rN - (s.reg rR - s.reg rP) + (s.reg rM1 - s.reg rrG)) % 2 ^ w =
        s.reg rM1 - s.reg rrG + (s.reg rN - (s.reg rR - s.reg rP)) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [pMid, sq, Cmd.ev, ROp.toOp, Cond.eval, Op.sem, setReg, rg_eq_iff,
      apply_ite St.reg, ite_apply, h64, hc, m2, m3, m4]
    exact hsp

theorem mid_tm (s : St NR) : pMid.tm x w s ≤ 60 := by
  simp [pMid, sq, Cmd.tm]

/-! ### The pre-pass loop -/

def preBody : Cmd := sq [pAdv, pPre, pFin0]

theorem preStep_le (m3 c gIn fIn rnk : ℕ) (st : PreSt) (h1 : st.cs ≤ c) (h2 : st.nR ≤ c)
    (h3 : st.P ≤ c) :
    (preStep m3 c gIn fIn rnk st).cs ≤ c + 1 ∧ (preStep m3 c gIn fIn rnk st).nR ≤ c + 1 ∧
      (preStep m3 c gIn fIn rnk st).P ≤ c + 1 := by
  unfold preStep
  split_ifs <;> (try dsimp only) <;> omega

/-- The invariant of the pre-pass loop, before the iteration for cut `k`. -/
structure PreLoop (w b : ℕ) (S : Finset ℕ) (E0 m : ℕ) (s0 : St NR) (k : ℕ) (s : St NR) : Prop where
  hC : s.reg rC = k
  hok : RegOK w s
  hfr : ∀ q : Reg, q.val ∉ preBody.wr → s.reg q = s0.reg q
  hrsE : s.reg rsE = E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k
  hgIn : s.reg gIn = ind (k ≠ 0 ∧ k - 1 ∈ S)
  hrnk : s.reg rnk = rankIn S k
  hpre : PreInv S m k (preOf s)
  hcs : (preOf s).cs ≤ k
  hnR : (preOf s).nR ≤ k
  hPb : (preOf s).P ≤ k

theorem pre_loop_step (b : ℕ) (S : Finset ℕ) (E0 m : ℕ) (s0 : St NR)
    (hE0 : E0 = Nat.ofDigits (2 ^ (b + 1)) ((List.range (2 ^ (b + 1))).filter (bdy S)))
    (hne : (List.range (2 ^ (b + 1))).filter (bdy S) ≠ [])
    (he1 : s0.reg e1 = b + 1) (hM3 : s0.reg rM3 = m + 3)
    (hw : 2 * 2 ^ (b + 1) + m + 3 < 2 ^ w) (k : ℕ) (hk : k < 2 ^ (b + 1)) (s : St NR)
    (h : PreLoop w b S E0 m s0 k s) :
    PreLoop w b S E0 m s0 (k + 1) (preBody.ev x w s) ∧ preBody.tm x w s ≤ 6 * (b + 1) + 50 := by
  obtain ⟨hC, hok, hfr, hrsE, hgIn, hrnk, hpre, hcs, hnR, hPb⟩ := h
  have h1w : 1 < 2 ^ w := by omega
  have e1s : s.reg e1 = b + 1 := by rw [hfr _ (by decide), he1]
  have m3s : s.reg rM3 = m + 3 := by rw [hfr _ (by decide), hM3]
  have hfr' : ∀ q : Reg, q.val ∉ preBody.wr → (preBody.ev x w s).reg q = s0.reg q :=
    fun q hq => (Cmd.ev_frame _ s q hq).trans (hfr q hq)
  have ok' : RegOK w (preBody.ev x w s) := Cmd.ev_regOK _ (by decide) s hok
  have hev : preBody.ev x w s = pFin0.ev x w (pPre.ev x w (pAdv.ev x w s)) := rfl
  have htm : preBody.tm x w s = pAdv.tm x w s + (pPre.tm x w (pAdv.ev x w s) +
      pFin0.tm x w (pPre.ev x w (pAdv.ev x w s))) := rfl
  rw [hev] at hfr' ok'
  rw [hev, htm]
  have t1 := adv_tm (x := x) (w := w) s
  rw [e1s] at t1
  -- advance
  obtain ⟨a1, a2⟩ := adv_spec (x := x) (w := w) s (hok _) h1w
  rw [hrsE, e1s, hC, hgIn] at a1
  rw [hrsE, e1s, hC] at a2
  obtain ⟨am1, am2⟩ := adv_math b S E0 hE0 hne k hk
  rw [am1] at a1
  rw [am2] at a2
  have f1 : ∀ q : Reg, q.val ∉ pAdv.wr → (pAdv.ev x w s).reg q = s.reg q :=
    fun q hq => Cmd.ev_frame _ s q hq
  have ok1 : RegOK w (pAdv.ev x w s) := Cmd.ev_regOK _ (by decide) s hok
  generalize pAdv.ev x w s = s1 at a1 a2 f1 ok1 hfr' ok' ⊢
  have hpo1 : preOf s1 = preOf s := by
    unfold preOf
    rw [f1 rcs (by decide), f1 rnR (by decide), f1 rfd (by decide), f1 rP (by decide),
      f1 rR (by decide), f1 rgf (by decide), f1 rG1 (by decide), f1 rrG (by decide)]
  -- payload
  have hcs1 : s1.reg rcs ≤ k := by rw [f1 _ (by decide)]; exact hcs
  have hnR1 : s1.reg rnR ≤ k := by rw [f1 _ (by decide)]; exact hnR
  have p1 := pre_spec (x := x) (w := w) s1 (by omega)
    (by rw [f1 rM3 (by decide), m3s]; omega)
  rw [f1 rM3 (by decide), m3s, f1 rC (by decide), hC, f1 gIn (by decide), hgIn, a1,
    f1 rnk (by decide), hrnk, hpo1] at p1
  have f2 : ∀ q : Reg, q.val ∉ pPre.wr → (pPre.ev x w s1).reg q = s1.reg q :=
    fun q hq => Cmd.ev_frame _ s1 q hq
  have ok2 : RegOK w (pPre.ev x w s1) := Cmd.ev_regOK _ (by decide) s1 ok1
  have t2 := pre_tm (x := x) (w := w) s1
  generalize pPre.ev x w s1 = s2 at p1 f2 ok2 hfr' ok' ⊢
  -- end of the iteration
  have hrl := rankIn_le S k
  have hil := ind_le (k ∈ S)
  obtain ⟨c1, c2, c3⟩ := fin0_spec (x := x) (w := w) s2
    (by rw [f2 rnk (by decide), f1 rnk (by decide), hrnk, f2 fIn (by decide), a1]; omega)
    (by rw [f2 rC (by decide), f1 rC (by decide), hC]; omega)
  rw [f2 rnk (by decide), f1 rnk (by decide), hrnk, f2 fIn (by decide), a1] at c1
  rw [f2 fIn (by decide), a1] at c2
  rw [f2 rC (by decide), f1 rC (by decide), hC] at c3
  have f3 : ∀ q : Reg, q.val ∉ pFin0.wr → (pFin0.ev x w s2).reg q = s2.reg q :=
    fun q hq => Cmd.ev_frame _ s2 q hq
  have hpo3 : preOf (pFin0.ev x w s2) = preOf s2 := by
    unfold preOf
    rw [f3 rcs (by decide), f3 rnR (by decide), f3 rfd (by decide), f3 rP (by decide),
      f3 rR (by decide), f3 rgf (by decide), f3 rG1 (by decide), f3 rrG (by decide)]
  have hbd := preStep_le (m + 3) k (ind (k ≠ 0 ∧ k - 1 ∈ S)) (ind (k ∈ S)) (rankIn S k)
    (preOf s) hcs hnR hPb
  have t3 : pFin0.tm x w s2 ≤ 3 := by simp [pFin0, sq, Cmd.tm]
  refine ⟨⟨c3, ok', hfr', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [f3 rsE (by decide), f2 rsE (by decide), a2]
  · rw [c2, ind_succ_mem]
  · rw [c1, rankIn_succ]
  · rw [hpo3, p1]; exact pre_step S m k (preOf s) hpre
  · rw [hpo3, p1]; exact hbd.1
  · rw [hpo3, p1]; exact hbd.2.1
  · rw [hpo3, p1]; exact hbd.2.2

end prepass

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### The main scan -/

/-- The mathematical data of the main scan. -/
structure Ctx where
  b : ℕ
  S : Finset ℕ
  SB : Finset ℕ
  SB2 : Finset ℕ
  xv : ℕ
  kk : ℕ
  N : ℕ
  a : ℕ
  sp : ℕ
  P : ℕ
  Q : ℕ
  R : ℕ
  n1 : ℕ
  d1 : ℕ
  RP : ℕ
  E0 : ℕ
  S0 : ℕ
  T0 : ℕ
  sg : ℕ → ℕ

/-- The state number found at cut `i` by the scan. -/
def Ctx.stt (c : Ctx) (i : ℕ) : ℕ :=
  if isJ c.SB c.SB2 c.xv i = true then
    c.T0 / (2 ^ c.b) ^ cnt (isJ c.SB c.SB2 c.xv) i % 2 ^ c.b
  else c.sg i

structure Good (c : Ctx) (w : ℕ) : Prop where
  hb : 1 ≤ c.b
  hpc : Pieces c.S c.SB c.SB2 c.xv c.N c.a c.kk c.sp c.P c.Q c.R c.n1 c.d1 c.RP
  hE0 : c.E0 = Nat.ofDigits (2 ^ (c.b + 1)) ((List.range (2 ^ (c.b + 1))).filter (bdy c.S))
  hne : (List.range (2 ^ (c.b + 1))).filter (bdy c.S) ≠ []
  hS0 : c.S0 =
    Nat.ofDigits (2 ^ c.b) (((List.range (2 ^ (c.b + 1))).filter (bdy c.S)).map c.sg)
  hsg : ∀ i, c.sg i < 2 ^ c.b
  hcB : ∀ k, cnt (bdy c.SB) k ≤ 128
  hcB2 : ∀ k, cnt (bdy c.SB2) k ≤ 128
  hN : c.N ≤ 2 ^ (c.b + 1)
  hn1 : c.n1 ≤ 2 ^ (c.b + 1)
  hd1 : c.d1 ≤ 2 * 2 ^ (c.b + 1)
  hw : (c.b + 1) * 130 ≤ w

theorem Good.stt_lt {c : Ctx} {w : ℕ} (hg : Good c w) (i : ℕ) : c.stt i < 2 ^ c.b := by
  unfold Ctx.stt
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact hg.hsg i

theorem Good.pow_facts {c : Ctx} {w : ℕ} (hg : Good c w) :
    8 * 2 ^ (c.b + 1) < 2 ^ w ∧ (c.b + 1) * 130 < 2 ^ w := by
  have h0 := hg.hw
  have h1 : c.b + 5 ≤ w := by omega
  have h2 : 2 ^ (c.b + 5) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 2 ^ (c.b + 5) = 16 * 2 ^ (c.b + 1) := by ring
  have h4 : w < 2 ^ w := Nat.lt_two_pow_self
  have h5 : 0 < 2 ^ (c.b + 1) := by positivity
  constructor <;> omega

theorem cnt_le (p : ℕ → Bool) (k : ℕ) : cnt p k ≤ k := by
  induction k with
  | zero => rw [cnt_zero]
  | succ k ih => rw [cnt_succ]; split_ifs <;> omega

section mainloop

variable {x : List Bool} {w : ℕ}

theorem adv_phase (b : ℕ) (S : Finset ℕ) (E0 : ℕ)
    (hE0 : E0 = Nat.ofDigits (2 ^ (b + 1)) ((List.range (2 ^ (b + 1))).filter (bdy S)))
    (hne : (List.range (2 ^ (b + 1))).filter (bdy S) ≠ []) (k : ℕ) (hk : k < 2 ^ (b + 1))
    (s : St NR) (hok : RegOK w s) (h1w : 1 < 2 ^ w)
    (hrsE : s.reg rsE = E0 / (2 ^ (b + 1)) ^ cnt (bdy S) k) (he1 : s.reg e1 = b + 1)
    (hC : s.reg rC = k) (hgIn : s.reg gIn = ind (k ≠ 0 ∧ k - 1 ∈ S)) :
    (pAdv.ev x w s).reg fIn = ind (k ∈ S) ∧
    (pAdv.ev x w s).reg rsE = E0 / (2 ^ (b + 1)) ^ cnt (bdy S) (k + 1) := by
  obtain ⟨a1, a2⟩ := adv_spec (x := x) (w := w) s (hok _) h1w
  rw [hrsE, he1, hC, hgIn] at a1
  rw [hrsE, he1, hC] at a2
  obtain ⟨am1, am2⟩ := adv_math b S E0 hE0 hne k hk
  rw [am1] at a1
  rw [am2] at a2
  exact ⟨a1, a2⟩

theorem piece_phase (c : Ctx) (hg : Good c w) (k : ℕ) (hk : k < 2 ^ (c.b + 1)) (s : St NR)
    (hfIn : s.reg fIn = ind (k ∈ c.S)) (hC : s.reg rC = k) (hrnk : s.reg rnk = rankIn c.S k)
    (hsp : s.reg rsp = c.sp) (hP : s.reg rP = c.P) (hQ : s.reg rQ = c.Q) (hR : s.reg rR = c.R)
    (hn1 : s.reg rn1 = c.n1) (hd1 : s.reg rd1 = c.d1) (hRP : s.reg rRP = c.RP)
    (hN : s.reg rN = c.N) (hA : s.reg rA = c.a) (hK : s.reg rK = c.kk)
    (hK2 : s.reg rK2 = 2 * c.kk) :
    (pPiece.ev x w s).reg fB = ind (k ∈ c.SB) ∧ (pPiece.ev x w s).reg fB2 = ind (k ∈ c.SB2) ∧
    (pPiece.ev x w s).reg fX = ind (k = c.xv) := by
  obtain ⟨pw1, -⟩ := hg.pow_facts
  have hpos : 0 < 2 ^ (c.b + 1) := by positivity
  have hrl := rankIn_le c.S k
  have h1 := hg.hN
  have h2 := hg.hn1
  have h3 := hg.hd1
  obtain ⟨p1, p2, p3⟩ := piece_spec (x := x) (w := w) s
    (by rw [hrnk, hn1, hN]; omega) (by rw [hC, hd1, hN]; omega) (by omega)
  have hu : uOf s = arcU (rankF c.sp k (rankIn c.S k) c.P c.Q c.R c.n1 c.d1 c.RP) c.N c.a := by
    unfold uOf
    rw [hsp, hC, hrnk, hP, hQ, hR, hn1, hd1, hRP, hN, hA]
  rw [hu, hfIn, hK] at p1
  rw [hu, hfIn, hK, hK2] at p2 p3
  obtain ⟨f1, f2, f3⟩ := flags_math hg.hpc k
  rw [f1] at p1
  rw [f2] at p2
  rw [f3] at p3
  exact ⟨p1, p2, p3⟩

theorem ds_phase (c : Ctx) (hg : Good c w) (k : ℕ) (s : St NR)
    (hgIn : s.reg gIn = ind (k ≠ 0 ∧ k - 1 ∈ c.S)) (hfIn : s.reg fIn = ind (k ∈ c.S))
    (hgB : s.reg gB = ind (k ≠ 0 ∧ k - 1 ∈ c.SB)) (hfB : s.reg fB = ind (k ∈ c.SB))
    (hgX : s.reg gX = ind (k ≠ 0 ∧ k - 1 = c.xv)) (hfX : s.reg fX = ind (k = c.xv))
    (hgB2 : s.reg gB2 = ind (k ≠ 0 ∧ k - 1 ∈ c.SB2)) (hfB2 : s.reg fB2 = ind (k ∈ c.SB2)) :
    (pDS.ev x w s).reg rsel =
      (if isJ c.SB c.SB2 c.xv k = true then 2 else if bdy c.S k = true then 1 else 0) ∧
    ((pDS.ev x w s).reg tB % 2 = 1 ↔ bdy c.SB k = true) ∧
    ((pDS.ev x w s).reg tB2 % 2 = 1 ↔ bdy c.SB2 k = true) := by
  obtain ⟨pw1, -⟩ := hg.pow_facts
  have hpos : 0 < 2 ^ (c.b + 1) := by positivity
  obtain ⟨d1, d2, d3⟩ := ds_spec (x := x) (w := w) s (by omega)
    (by rw [hgB]; exact ind_le _) (by rw [hfB]; exact ind_le _)
    (by rw [hgX]; exact ind_le _) (by rw [hfX]; exact ind_le _)
    (by rw [hgB2]; exact ind_le _) (by rw [hfB2]; exact ind_le _)
  rw [hgIn, hfIn, hgB, hfB, hgX, hfX, hgB2, hfB2, (cut_facts hg.hpc k).2.2.2.2.2] at d1
  rw [hgB, hfB] at d2
  rw [hgB2, hfB2] at d3
  refine ⟨d1, ?_, ?_⟩
  · rw [d2, bdy_iff]
  · rw [d3, bdy_iff]

theorem pop_phase (c : Ctx) (hg : Good c w) (k : ℕ) (hk : k < 2 ^ (c.b + 1)) (s : St NR)
    (hok : RegOK w s)
    (hsel : s.reg rsel =
      if isJ c.SB c.SB2 c.xv k = true then 2 else if bdy c.S k = true then 1 else 0)
    (hrsS : s.reg rsS = c.S0 / (2 ^ c.b) ^ cnt (bdy c.S) k)
    (hrsT : s.reg rsT = c.T0 / (2 ^ c.b) ^ cnt (isJ c.SB c.SB2 c.xv) k)
    (h109 : s.reg (rg 109) = cnt (isJ c.SB c.SB2 c.xv) k) (he0 : s.reg e0 = c.b) :
    (pPop.ev x w s).reg rsS = c.S0 / (2 ^ c.b) ^ cnt (bdy c.S) (k + 1) ∧
    (pPop.ev x w s).reg rsT = c.T0 / (2 ^ c.b) ^ cnt (isJ c.SB c.SB2 c.xv) (k + 1) ∧
    (pPop.ev x w s).reg (rg 109) = cnt (isJ c.SB c.SB2 c.xv) (k + 1) ∧
    (isJ c.SB c.SB2 c.xv k = true ∨ bdy c.S k = true → (pPop.ev x w s).reg rst = c.stt k) := by
  obtain ⟨pw1, -⟩ := hg.pow_facts
  have hpos : 0 < 2 ^ (c.b + 1) := by positivity
  have hJX := (cut_facts hg.hpc k).1
  have hcl := cnt_le (isJ c.SB c.SB2 c.xv) k
  rw [div_step, div_step, cnt_succ]
  by_cases hj : isJ c.SB c.SB2 c.xv k = true
  · have hnx : ¬ bdy c.S k = true := hJX hj
    rw [if_pos hj] at hsel
    obtain ⟨p1, p2, p3, p4⟩ := pop2 (x := x) (w := w) s hsel (hok _) (by rw [h109]; omega)
    rw [p2, p3, p4, if_neg hnx, if_pos hj, if_pos hj, hrsS, hrsT, he0, h109]
    refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
    rw [p1, hrsT, he0]
    unfold Ctx.stt
    rw [if_pos hj]
  · rw [if_neg hj] at hsel
    by_cases hx : bdy c.S k = true
    · rw [if_pos hx] at hsel
      obtain ⟨p1, p2, p3, p4⟩ := pop1 (x := x) (w := w) s hsel (hok _)
      rw [p2, p3, p4, if_pos hx, if_neg hj, if_neg hj, hrsS, hrsT, he0, h109]
      refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
      rw [p1, hrsS, he0]
      unfold Ctx.stt
      rw [if_neg hj, hg.hS0]
      exact pop_digit (2 ^ c.b) (by positivity) c.sg (bdy c.S) hk hx (fun i _ => hg.hsg i)
    · rw [if_neg hx] at hsel
      rw [pop0 s hsel, if_neg hx, if_neg hj, if_neg hj]
      exact ⟨hrsS, hrsT, h109, fun h => absurd h (by tauto)⟩

theorem pushB_phase (c : Ctx) (hg : Good c w) (k : ℕ) (hk : k < 2 ^ (c.b + 1)) (s : St NR)
    (htB : s.reg tB % 2 = 1 ↔ bdy c.SB k = true) (hC : s.reg rC = k)
    (hst : bdy c.SB k = true → s.reg rst = c.stt k)
    (h105 : s.reg (rg 105) = acc (2 ^ (c.b + 1)) id (bdy c.SB) k)
    (hshB : s.reg shB = (c.b + 1) * cnt (bdy c.SB) k)
    (h106 : s.reg (rg 106) = acc (2 ^ c.b) c.stt (bdy c.SB) k)
    (hshBs : s.reg shBs = c.b * cnt (bdy c.SB) k)
    (he1 : s.reg e1 = c.b + 1) (he0 : s.reg e0 = c.b) :
    (pPushB.ev x w s).reg (rg 105) = acc (2 ^ (c.b + 1)) id (bdy c.SB) (k + 1) ∧
    (pPushB.ev x w s).reg shB = (c.b + 1) * cnt (bdy c.SB) (k + 1) ∧
    (pPushB.ev x w s).reg (rg 106) = acc (2 ^ c.b) c.stt (bdy c.SB) (k + 1) ∧
    (pPushB.ev x w s).reg shBs = c.b * cnt (bdy c.SB) (k + 1) := by
  by_cases hp : bdy c.SB k = true
  · obtain ⟨m1, m2⟩ := push_math (c.b + 1) id (bdy c.SB) k hp
    obtain ⟨m3, m4⟩ := push_math c.b c.stt (bdy c.SB) k hp
    have m1' : acc (2 ^ (c.b + 1)) id (bdy c.SB) k + k * 2 ^ ((c.b + 1) * cnt (bdy c.SB) k) =
        acc (2 ^ (c.b + 1)) id (bdy c.SB) (k + 1) := m1
    have h0 := hg.hw
    have hcb := hg.hcB (k + 1)
    obtain ⟨-, pw2⟩ := hg.pow_facts
    have b1 : acc (2 ^ (c.b + 1)) id (bdy c.SB) (k + 1) < 2 ^ w :=
      acc_lt_w (c.b + 1) w id _ (k + 1) (by omega) (fun i hi => by simp only [id]; omega) hcb
        (by omega)
    have b3 : acc (2 ^ c.b) c.stt (bdy c.SB) (k + 1) < 2 ^ w :=
      acc_lt_w c.b w c.stt _ (k + 1) hg.hb (fun i _ => hg.stt_lt i) hcb (by omega)
    have b2 : (c.b + 1) * cnt (bdy c.SB) (k + 1) < 2 ^ w := by
      have : (c.b + 1) * cnt (bdy c.SB) (k + 1) ≤ (c.b + 1) * 128 := Nat.mul_le_mul_left _ hcb
      omega
    have b4 : c.b * cnt (bdy c.SB) (k + 1) < 2 ^ w := by
      have : c.b * cnt (bdy c.SB) (k + 1) ≤ c.b * 128 := Nat.mul_le_mul_left _ hcb
      omega
    obtain ⟨q1, q2, q3, q4⟩ := pushB_yes (x := x) (w := w) s (htB.2 hp)
      (by rw [h105, hC, hshB, m1']; exact b1)
      (by rw [hshB, he1, m2]; exact b2)
      (by rw [h106, hst hp, hshBs, m3]; exact b3)
      (by rw [hshBs, he0, m4]; exact b4)
    rw [q1, q2, q3, q4, h105, hC, hshB, he1, h106, hst hp, hshBs, he0, m1', m2, m3, m4]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨m1, m2⟩ := nopush_math (2 ^ (c.b + 1)) id (bdy c.SB) k hp
    obtain ⟨m3, -⟩ := nopush_math (2 ^ c.b) c.stt (bdy c.SB) k hp
    rw [pushB_no s (fun h => hp (htB.1 h)), m1, m2, m3]
    exact ⟨h105, hshB, h106, hshBs⟩

theorem pushB2_phase (c : Ctx) (hg : Good c w) (k : ℕ) (hk : k < 2 ^ (c.b + 1)) (s : St NR)
    (htB : s.reg tB2 % 2 = 1 ↔ bdy c.SB2 k = true) (hC : s.reg rC = k)
    (hst : bdy c.SB2 k = true → s.reg rst = c.stt k)
    (h105 : s.reg (rg 107) = acc (2 ^ (c.b + 1)) id (bdy c.SB2) k)
    (hshB : s.reg shB2 = (c.b + 1) * cnt (bdy c.SB2) k)
    (h106 : s.reg (rg 108) = acc (2 ^ c.b) c.stt (bdy c.SB2) k)
    (hshBs : s.reg shB2s = c.b * cnt (bdy c.SB2) k)
    (he1 : s.reg e1 = c.b + 1) (he0 : s.reg e0 = c.b) :
    (pPushB2.ev x w s).reg (rg 107) = acc (2 ^ (c.b + 1)) id (bdy c.SB2) (k + 1) ∧
    (pPushB2.ev x w s).reg shB2 = (c.b + 1) * cnt (bdy c.SB2) (k + 1) ∧
    (pPushB2.ev x w s).reg (rg 108) = acc (2 ^ c.b) c.stt (bdy c.SB2) (k + 1) ∧
    (pPushB2.ev x w s).reg shB2s = c.b * cnt (bdy c.SB2) (k + 1) := by
  by_cases hp : bdy c.SB2 k = true
  · obtain ⟨m1, m2⟩ := push_math (c.b + 1) id (bdy c.SB2) k hp
    obtain ⟨m3, m4⟩ := push_math c.b c.stt (bdy c.SB2) k hp
    have m1' : acc (2 ^ (c.b + 1)) id (bdy c.SB2) k + k * 2 ^ ((c.b + 1) * cnt (bdy c.SB2) k) =
        acc (2 ^ (c.b + 1)) id (bdy c.SB2) (k + 1) := m1
    have h0 := hg.hw
    have hcb := hg.hcB2 (k + 1)
    obtain ⟨-, pw2⟩ := hg.pow_facts
    have b1 : acc (2 ^ (c.b + 1)) id (bdy c.SB2) (k + 1) < 2 ^ w :=
      acc_lt_w (c.b + 1) w id _ (k + 1) (by omega) (fun i hi => by simp only [id]; omega) hcb
        (by omega)
    have b3 : acc (2 ^ c.b) c.stt (bdy c.SB2) (k + 1) < 2 ^ w :=
      acc_lt_w c.b w c.stt _ (k + 1) hg.hb (fun i _ => hg.stt_lt i) hcb (by omega)
    have b2 : (c.b + 1) * cnt (bdy c.SB2) (k + 1) < 2 ^ w := by
      have : (c.b + 1) * cnt (bdy c.SB2) (k + 1) ≤ (c.b + 1) * 128 := Nat.mul_le_mul_left _ hcb
      omega
    have b4 : c.b * cnt (bdy c.SB2) (k + 1) < 2 ^ w := by
      have : c.b * cnt (bdy c.SB2) (k + 1) ≤ c.b * 128 := Nat.mul_le_mul_left _ hcb
      omega
    obtain ⟨q1, q2, q3, q4⟩ := pushB2_yes (x := x) (w := w) s (htB.2 hp)
      (by rw [h105, hC, hshB, m1']; exact b1)
      (by rw [hshB, he1, m2]; exact b2)
      (by rw [h106, hst hp, hshBs, m3]; exact b3)
      (by rw [hshBs, he0, m4]; exact b4)
    rw [q1, q2, q3, q4, h105, hC, hshB, he1, h106, hst hp, hshBs, he0, m1', m2, m3, m4]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨m1, m2⟩ := nopush_math (2 ^ (c.b + 1)) id (bdy c.SB2) k hp
    obtain ⟨m3, -⟩ := nopush_math (2 ^ c.b) c.stt (bdy c.SB2) k hp
    rw [pushB2_no s (fun h => hp (htB.1 h)), m1, m2, m3]
    exact ⟨h105, hshB, h106, hshBs⟩

theorem piv_phase (c : Ctx) (hg : Good c w) (k : ℕ) (s : St NR)
    (hfX : s.reg fX = ind (k = c.xv)) (hgX : s.reg gX = ind (k ≠ 0 ∧ k - 1 = c.xv))
    (hC : s.reg rC = k)
    (hst : isJ c.SB c.SB2 c.xv k = true ∨ bdy c.S k = true → s.reg rst = c.stt k)
    (h102 : c.xv < k → s.reg (rg 102) = c.xv) (h103 : c.xv < k → s.reg (rg 103) = c.stt c.xv)
    (h104 : c.xv + 1 < k → s.reg (rg 104) = c.stt (c.xv + 1)) :
    (c.xv < k + 1 → (pPiv.ev x w s).reg (rg 102) = c.xv) ∧
    (c.xv < k + 1 → (pPiv.ev x w s).reg (rg 103) = c.stt c.xv) ∧
    (c.xv + 1 < k + 1 → (pPiv.ev x w s).reg (rg 104) = c.stt (c.xv + 1)) := by
  obtain ⟨p1, p2, p3⟩ := piv_spec (x := x) (w := w) s
  obtain ⟨-, -, -, cx, cp, -⟩ := cut_facts hg.hpc k
  rw [p1, p2, p3, hfX, hgX, hC]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hkx : k = c.xv
    · rw [show ind (k = c.xv) = 1 from if_pos hkx, if_neg (by norm_num), hkx]
    · rw [show ind (k = c.xv) = 0 from if_neg hkx, if_pos rfl]
      exact h102 (by omega)
  · by_cases hkx : k = c.xv
    · rw [show ind (k = c.xv) = 1 from if_pos hkx, if_neg (by norm_num), hst (cx hkx), hkx]
    · rw [show ind (k = c.xv) = 0 from if_neg hkx, if_pos rfl]
      exact h103 (by omega)
  · by_cases hkx : k ≠ 0 ∧ k - 1 = c.xv
    · have hk1 : k = c.xv + 1 := by omega
      rw [show ind (k ≠ 0 ∧ k - 1 = c.xv) = 1 from if_pos hkx, if_neg (by norm_num),
        hst (cp hkx), hk1]
    · rw [show ind (k ≠ 0 ∧ k - 1 = c.xv) = 0 from if_neg hkx, if_pos rfl]
      exact h104 (by omega)

def mainBody : Cmd := sq [pAdv, pPiece, pDS, pPop, pPushB, pPushB2, pPiv, pFin]

/-- The constants of the main loop, in the state at its start. -/
structure MainConst (c : Ctx) (s0 : St NR) : Prop where
  he0 : s0.reg e0 = c.b
  he1 : s0.reg e1 = c.b + 1
  hK : s0.reg rK = c.kk
  hK2 : s0.reg rK2 = 2 * c.kk
  hN : s0.reg rN = c.N
  hA : s0.reg rA = c.a
  hsp : s0.reg rsp = c.sp
  hP : s0.reg rP = c.P
  hQ : s0.reg rQ = c.Q
  hR : s0.reg rR = c.R
  hn1 : s0.reg rn1 = c.n1
  hd1 : s0.reg rd1 = c.d1
  hRP : s0.reg rRP = c.RP

/-- The invariant of the main loop, before the iteration for cut `k`. -/
structure MainLoop (w : ℕ) (c : Ctx) (s0 : St NR) (k : ℕ) (s : St NR) : Prop where
  hC : s.reg rC = k
  hok : RegOK w s
  hfr : ∀ q : Reg, q.val ∉ mainBody.wr → s.reg q = s0.reg q
  hrsE : s.reg rsE = c.E0 / (2 ^ (c.b + 1)) ^ cnt (bdy c.S) k
  hgIn : s.reg gIn = ind (k ≠ 0 ∧ k - 1 ∈ c.S)
  hrnk : s.reg rnk = rankIn c.S k
  hgB : s.reg gB = ind (k ≠ 0 ∧ k - 1 ∈ c.SB)
  hgX : s.reg gX = ind (k ≠ 0 ∧ k - 1 = c.xv)
  hgB2 : s.reg gB2 = ind (k ≠ 0 ∧ k - 1 ∈ c.SB2)
  hrsS : s.reg rsS = c.S0 / (2 ^ c.b) ^ cnt (bdy c.S) k
  hrsT : s.reg rsT = c.T0 / (2 ^ c.b) ^ cnt (isJ c.SB c.SB2 c.xv) k
  h109 : s.reg (rg 109) = cnt (isJ c.SB c.SB2 c.xv) k
  h105 : s.reg (rg 105) = acc (2 ^ (c.b + 1)) id (bdy c.SB) k
  hshB : s.reg shB = (c.b + 1) * cnt (bdy c.SB) k
  h106 : s.reg (rg 106) = acc (2 ^ c.b) c.stt (bdy c.SB) k
  hshBs : s.reg shBs = c.b * cnt (bdy c.SB) k
  h107 : s.reg (rg 107) = acc (2 ^ (c.b + 1)) id (bdy c.SB2) k
  hshB2 : s.reg shB2 = (c.b + 1) * cnt (bdy c.SB2) k
  h108 : s.reg (rg 108) = acc (2 ^ c.b) c.stt (bdy c.SB2) k
  hshB2s : s.reg shB2s = c.b * cnt (bdy c.SB2) k
  h102 : c.xv < k → s.reg (rg 102) = c.xv
  h103 : c.xv < k → s.reg (rg 103) = c.stt c.xv
  h104 : c.xv + 1 < k → s.reg (rg 104) = c.stt (c.xv + 1)

end mainloop

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

section mainstep

variable {x : List Bool} {w : ℕ}

theorem fr2 (a b : Cmd) (s : St NR) (q : Reg) (h : q.val ∉ a.wr ++ b.wr) :
    (b.ev x w (a.ev x w s)).reg q = s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [Cmd.ev_frame b _ q h.2, Cmd.ev_frame a _ q h.1]

theorem fr3 (a b c : Cmd) (s : St NR) (q : Reg) (h : q.val ∉ a.wr ++ (b.wr ++ c.wr)) :
    (c.ev x w (b.ev x w (a.ev x w s))).reg q = s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [fr2 b c _ q h.2, Cmd.ev_frame a _ q h.1]

theorem fr4 (a b c d : Cmd) (s : St NR) (q : Reg)
    (h : q.val ∉ a.wr ++ (b.wr ++ (c.wr ++ d.wr))) :
    (d.ev x w (c.ev x w (b.ev x w (a.ev x w s)))).reg q = s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [fr3 b c d _ q h.2, Cmd.ev_frame a _ q h.1]

theorem fr5 (a b c d e : Cmd) (s : St NR) (q : Reg)
    (h : q.val ∉ a.wr ++ (b.wr ++ (c.wr ++ (d.wr ++ e.wr)))) :
    (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s))))).reg q = s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [fr4 b c d e _ q h.2, Cmd.ev_frame a _ q h.1]

theorem fr6 (a b c d e f : Cmd) (s : St NR) (q : Reg)
    (h : q.val ∉ a.wr ++ (b.wr ++ (c.wr ++ (d.wr ++ (e.wr ++ f.wr))))) :
    (f.ev x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s)))))).reg q = s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [fr5 b c d e f _ q h.2, Cmd.ev_frame a _ q h.1]

theorem fr7 (a b c d e f g : Cmd) (s : St NR) (q : Reg)
    (h : q.val ∉ a.wr ++ (b.wr ++ (c.wr ++ (d.wr ++ (e.wr ++ (f.wr ++ g.wr)))))) :
    (g.ev x w (f.ev x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s))))))).reg q =
      s.reg q := by
  rw [List.mem_append, not_or] at h
  rw [fr6 b c d e f g _ q h.2, Cmd.ev_frame a _ q h.1]

theorem ev_sq8 (a b c d e f g h : Cmd) (s : St NR) :
    (sq [a, b, c, d, e, f, g, h]).ev x w s =
      h.ev x w (g.ev x w (f.ev x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s))))))) :=
  rfl

theorem tm_sq8 (a b c d e f g h : Cmd) (s : St NR) :
    (sq [a, b, c, d, e, f, g, h]).tm x w s =
      a.tm x w s + (b.tm x w (a.ev x w s) + (c.tm x w (b.ev x w (a.ev x w s)) +
        (d.tm x w (c.ev x w (b.ev x w (a.ev x w s))) +
        (e.tm x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s)))) +
        (f.tm x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s))))) +
        (g.tm x w (f.ev x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w (a.ev x w s)))))) +
        h.tm x w (g.ev x w (f.ev x w (e.ev x w (d.ev x w (c.ev x w (b.ev x w
          (a.ev x w s))))))))))))) :=
  rfl

theorem main_step (c : Ctx) (hg : Good c w) (s0 : St NR) (hc : MainConst c s0) (k : ℕ)
    (hk : k < 2 ^ (c.b + 1)) (s : St NR) (h : MainLoop w c s0 k s) :
    MainLoop w c s0 (k + 1) (mainBody.ev x w s) ∧ mainBody.tm x w s ≤ 1800 * (c.b + 1) := by
  obtain ⟨hC, hok, hfr, hrsE, hgIn, hrnk, hgB, hgX, hgB2, hrsS, hrsT, h109, h105, hshB, h106,
    hshBs, h107, hshB2, h108, hshB2s, h102, h103, h104⟩ := h
  obtain ⟨pw1, pw2⟩ := hg.pow_facts
  have hpos : 0 < 2 ^ (c.b + 1) := by positivity
  have e0s : s.reg e0 = c.b := by rw [hfr _ (by decide), hc.he0]
  have e1s : s.reg e1 = c.b + 1 := by rw [hfr _ (by decide), hc.he1]
  have hfr' : ∀ q : Reg, q.val ∉ mainBody.wr → (mainBody.ev x w s).reg q = s0.reg q :=
    fun q hq => (Cmd.ev_frame _ s q hq).trans (hfr q hq)
  have ok' : RegOK w (mainBody.ev x w s) := Cmd.ev_regOK _ (by decide) s hok
  -- the states after each phase
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = pAdv.ev x w s := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = pPiece.ev x w s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = pDS.ev x w s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = pPop.ev x w s3 := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = pPushB.ev x w s4 := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = pPushB2.ev x w s5 := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = pPiv.ev x w s6 := ⟨_, rfl⟩
  have hev : mainBody.ev x w s = pFin.ev x w s7 := by
    rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    exact ev_sq8 pAdv pPiece pDS pPop pPushB pPushB2 pPiv pFin s
  have htm : mainBody.tm x w s = pAdv.tm x w s + (pPiece.tm x w s1 + (pDS.tm x w s2 +
      (pPop.tm x w s3 + (pPushB.tm x w s4 + (pPushB2.tm x w s5 + (pPiv.tm x w s6 +
        pFin.tm x w s7)))))) := by
    rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    exact tm_sq8 pAdv pPiece pDS pPop pPushB pPushB2 pPiv pFin s
  rw [hev] at hfr' ok'
  rw [hev, htm]
  have F01 : ∀ q : Reg, q.val ∉ pAdv.wr →
      s1.reg q = s.reg q := by
    intro q hq
    rw [hs1]
    exact Cmd.ev_frame _ s q hq
  have F02 : ∀ q : Reg, q.val ∉ pAdv.wr ++ pPiece.wr →
      s2.reg q = s.reg q := by
    intro q hq
    rw [hs2, hs1]
    exact fr2 pAdv pPiece s q hq
  have F03 : ∀ q : Reg, q.val ∉ pAdv.wr ++ (pPiece.wr ++ pDS.wr) →
      s3.reg q = s.reg q := by
    intro q hq
    rw [hs3, hs2, hs1]
    exact fr3 pAdv pPiece pDS s q hq
  have F04 : ∀ q : Reg, q.val ∉ pAdv.wr ++ (pPiece.wr ++ (pDS.wr ++ pPop.wr)) →
      s4.reg q = s.reg q := by
    intro q hq
    rw [hs4, hs3, hs2, hs1]
    exact fr4 pAdv pPiece pDS pPop s q hq
  have F05 : ∀ q : Reg, q.val ∉ pAdv.wr ++ (pPiece.wr ++ (pDS.wr ++ (pPop.wr ++ pPushB.wr))) →
      s5.reg q = s.reg q := by
    intro q hq
    rw [hs5, hs4, hs3, hs2, hs1]
    exact fr5 pAdv pPiece pDS pPop pPushB s q hq
  have F06 : ∀ q : Reg, q.val ∉ pAdv.wr ++ (pPiece.wr ++ (pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ pPushB2.wr)))) →
      s6.reg q = s.reg q := by
    intro q hq
    rw [hs6, hs5, hs4, hs3, hs2, hs1]
    exact fr6 pAdv pPiece pDS pPop pPushB pPushB2 s q hq
  have F07 : ∀ q : Reg, q.val ∉ pAdv.wr ++ (pPiece.wr ++ (pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ (pPushB2.wr ++ pPiv.wr))))) →
      s7.reg q = s.reg q := by
    intro q hq
    rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    exact fr7 pAdv pPiece pDS pPop pPushB pPushB2 pPiv s q hq
  have F12 : ∀ q : Reg, q.val ∉ pPiece.wr →
      s2.reg q = s1.reg q := by
    intro q hq
    rw [hs2]
    exact Cmd.ev_frame _ s1 q hq
  have F17 : ∀ q : Reg, q.val ∉ pPiece.wr ++ (pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ (pPushB2.wr ++ pPiv.wr)))) →
      s7.reg q = s1.reg q := by
    intro q hq
    rw [hs7, hs6, hs5, hs4, hs3, hs2]
    exact fr6 pPiece pDS pPop pPushB pPushB2 pPiv s1 q hq
  have F18 : ∀ q : Reg, q.val ∉ pPiece.wr ++ (pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ (pPushB2.wr ++ (pPiv.wr ++ pFin.wr))))) →
      (pFin.ev x w s7).reg q = s1.reg q := by
    intro q hq
    rw [hs7, hs6, hs5, hs4, hs3, hs2]
    exact fr7 pPiece pDS pPop pPushB pPushB2 pPiv pFin s1 q hq
  have F26 : ∀ q : Reg, q.val ∉ pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ pPushB2.wr)) →
      s6.reg q = s2.reg q := by
    intro q hq
    rw [hs6, hs5, hs4, hs3]
    exact fr4 pDS pPop pPushB pPushB2 s2 q hq
  have F27 : ∀ q : Reg, q.val ∉ pDS.wr ++ (pPop.wr ++ (pPushB.wr ++ (pPushB2.wr ++ pPiv.wr))) →
      s7.reg q = s2.reg q := by
    intro q hq
    rw [hs7, hs6, hs5, hs4, hs3]
    exact fr5 pDS pPop pPushB pPushB2 pPiv s2 q hq
  have F34 : ∀ q : Reg, q.val ∉ pPop.wr →
      s4.reg q = s3.reg q := by
    intro q hq
    rw [hs4]
    exact Cmd.ev_frame _ s3 q hq
  have F35 : ∀ q : Reg, q.val ∉ pPop.wr ++ pPushB.wr →
      s5.reg q = s3.reg q := by
    intro q hq
    rw [hs5, hs4]
    exact fr2 pPop pPushB s3 q hq
  have F45 : ∀ q : Reg, q.val ∉ pPushB.wr →
      s5.reg q = s4.reg q := by
    intro q hq
    rw [hs5]
    exact Cmd.ev_frame _ s4 q hq
  have F46 : ∀ q : Reg, q.val ∉ pPushB.wr ++ pPushB2.wr →
      s6.reg q = s4.reg q := by
    intro q hq
    rw [hs6, hs5]
    exact fr2 pPushB pPushB2 s4 q hq
  have F48 : ∀ q : Reg, q.val ∉ pPushB.wr ++ (pPushB2.wr ++ (pPiv.wr ++ pFin.wr)) →
      (pFin.ev x w s7).reg q = s4.reg q := by
    intro q hq
    rw [hs7, hs6, hs5]
    exact fr4 pPushB pPushB2 pPiv pFin s4 q hq
  have F58 : ∀ q : Reg, q.val ∉ pPushB2.wr ++ (pPiv.wr ++ pFin.wr) →
      (pFin.ev x w s7).reg q = s5.reg q := by
    intro q hq
    rw [hs7, hs6]
    exact fr3 pPushB2 pPiv pFin s5 q hq
  have F68 : ∀ q : Reg, q.val ∉ pPiv.wr ++ pFin.wr →
      (pFin.ev x w s7).reg q = s6.reg q := by
    intro q hq
    rw [hs7]
    exact fr2 pPiv pFin s6 q hq
  have F78 : ∀ q : Reg, q.val ∉ pFin.wr →
      (pFin.ev x w s7).reg q = s7.reg q := by
    intro q hq
    exact Cmd.ev_frame _ s7 q hq
  have ok1 : RegOK w s1 := by rw [hs1]; exact Cmd.ev_regOK pAdv (by decide) s hok
  have ok2 : RegOK w s2 := by rw [hs2]; exact Cmd.ev_regOK pPiece (by decide) s1 ok1
  have ok3 : RegOK w s3 := by rw [hs3]; exact Cmd.ev_regOK pDS (by decide) s2 ok2
  -- phase 1: advance
  obtain ⟨a1, a2⟩ : s1.reg fIn = ind (k ∈ c.S) ∧
      s1.reg rsE = c.E0 / (2 ^ (c.b + 1)) ^ cnt (bdy c.S) (k + 1) := by
    rw [hs1]
    exact adv_phase c.b c.S c.E0 hg.hE0 hg.hne k hk s hok (by omega) hrsE e1s hC hgIn
  -- phase 2: the piece of position `k`
  obtain ⟨b1, b2, b3⟩ : s2.reg fB = ind (k ∈ c.SB) ∧ s2.reg fB2 = ind (k ∈ c.SB2) ∧
      s2.reg fX = ind (k = c.xv) := by
    rw [hs2]
    exact piece_phase c hg k hk s1 a1 (by rw [F01 _ (by decide), hC])
      (by rw [F01 _ (by decide), hrnk])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hsp])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hP])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hQ])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hR])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hn1])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hd1])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hRP])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hN])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hA])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hK])
      (by rw [F01 _ (by decide), hfr _ (by decide), hc.hK2])
  -- phase 3: the selector
  obtain ⟨d1, d2, d3⟩ : s3.reg rsel =
        (if isJ c.SB c.SB2 c.xv k = true then 2 else if bdy c.S k = true then 1 else 0) ∧
      (s3.reg tB % 2 = 1 ↔ bdy c.SB k = true) ∧ (s3.reg tB2 % 2 = 1 ↔ bdy c.SB2 k = true) := by
    rw [hs3]
    exact ds_phase c hg k s2 (by rw [F02 _ (by decide), hgIn]) (by rw [F12 _ (by decide), a1])
      (by rw [F02 _ (by decide), hgB]) b1 (by rw [F02 _ (by decide), hgX]) b3
      (by rw [F02 _ (by decide), hgB2]) b2
  -- phase 4: the state at the cut
  obtain ⟨p1, p2, p3, p4⟩ : s4.reg rsS = c.S0 / (2 ^ c.b) ^ cnt (bdy c.S) (k + 1) ∧
      s4.reg rsT = c.T0 / (2 ^ c.b) ^ cnt (isJ c.SB c.SB2 c.xv) (k + 1) ∧
      s4.reg (rg 109) = cnt (isJ c.SB c.SB2 c.xv) (k + 1) ∧
      (isJ c.SB c.SB2 c.xv k = true ∨ bdy c.S k = true → s4.reg rst = c.stt k) := by
    rw [hs4]
    exact pop_phase c hg k hk s3 ok3 d1 (by rw [F03 _ (by decide), hrsS])
      (by rw [F03 _ (by decide), hrsT]) (by rw [F03 _ (by decide), h109])
      (by rw [F03 _ (by decide), e0s])
  obtain ⟨-, cB, cB2, -, -, -⟩ := cut_facts hg.hpc k
  -- phase 5: the first arc
  obtain ⟨q1, q2, q3, q4⟩ : s5.reg (rg 105) = acc (2 ^ (c.b + 1)) id (bdy c.SB) (k + 1) ∧
      s5.reg shB = (c.b + 1) * cnt (bdy c.SB) (k + 1) ∧
      s5.reg (rg 106) = acc (2 ^ c.b) c.stt (bdy c.SB) (k + 1) ∧
      s5.reg shBs = c.b * cnt (bdy c.SB) (k + 1) := by
    rw [hs5]
    exact pushB_phase c hg k hk s4 (by rw [F34 _ (by decide)]; exact d2)
      (by rw [F04 _ (by decide), hC]) (fun hp => p4 (cB hp))
      (by rw [F04 _ (by decide), h105]) (by rw [F04 _ (by decide), hshB])
      (by rw [F04 _ (by decide), h106]) (by rw [F04 _ (by decide), hshBs])
      (by rw [F04 _ (by decide), e1s]) (by rw [F04 _ (by decide), e0s])
  -- phase 6: the second arc
  obtain ⟨r1, r2, r3, r4⟩ : s6.reg (rg 107) = acc (2 ^ (c.b + 1)) id (bdy c.SB2) (k + 1) ∧
      s6.reg shB2 = (c.b + 1) * cnt (bdy c.SB2) (k + 1) ∧
      s6.reg (rg 108) = acc (2 ^ c.b) c.stt (bdy c.SB2) (k + 1) ∧
      s6.reg shB2s = c.b * cnt (bdy c.SB2) (k + 1) := by
    rw [hs6]
    exact pushB2_phase c hg k hk s5 (by rw [F35 _ (by decide)]; exact d3)
      (by rw [F05 _ (by decide), hC]) (fun hp => by rw [F45 _ (by decide)]; exact p4 (cB2 hp))
      (by rw [F05 _ (by decide), h107]) (by rw [F05 _ (by decide), hshB2])
      (by rw [F05 _ (by decide), h108]) (by rw [F05 _ (by decide), hshB2s])
      (by rw [F05 _ (by decide), e1s]) (by rw [F05 _ (by decide), e0s])
  -- phase 7: the pivot
  obtain ⟨v1, v2, v3⟩ : (c.xv < k + 1 → s7.reg (rg 102) = c.xv) ∧
      (c.xv < k + 1 → s7.reg (rg 103) = c.stt c.xv) ∧
      (c.xv + 1 < k + 1 → s7.reg (rg 104) = c.stt (c.xv + 1)) := by
    rw [hs7]
    exact piv_phase c hg k s6 (by rw [F26 _ (by decide), b3]) (by rw [F06 _ (by decide), hgX])
      (by rw [F06 _ (by decide), hC]) (fun hp => by rw [F46 _ (by decide)]; exact p4 hp)
      (fun hx => by rw [F06 _ (by decide)]; exact h102 hx)
      (fun hx => by rw [F06 _ (by decide)]; exact h103 hx)
      (fun hx => by rw [F06 _ (by decide)]; exact h104 hx)
  -- phase 8: the end of the iteration
  have hrl := rankIn_le c.S k
  have hil := ind_le (k ∈ c.S)
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := fin_spec (x := x) (w := w) s7
    (by rw [F07 _ (by decide), hrnk, F17 _ (by decide), a1]; omega)
    (by rw [F07 _ (by decide), hC]; omega)
  rw [F07 _ (by decide), hrnk, F17 _ (by decide), a1] at w1
  rw [F17 _ (by decide), a1] at w2
  rw [F27 _ (by decide), b1] at w3
  rw [F27 _ (by decide), b3] at w4
  rw [F27 _ (by decide), b2] at w5
  rw [F07 _ (by decide), hC] at w6
  -- the running time
  have t1 := adv_tm (x := x) (w := w) s
  have t2 := piece_tm (x := x) (w := w) s1
  have t3 := ds_tm (x := x) (w := w) s2
  have t4 := pop_tm (x := x) (w := w) s3
  have t5 := pushB_tm (x := x) (w := w) s4
  have t6 := pushB2_tm (x := x) (w := w) s5
  have t7 := piv_tm (x := x) (w := w) s6
  have t8 : pFin.tm x w s7 ≤ 6 := by simp [pFin, sq, Cmd.tm]
  rw [e1s] at t1
  rw [F03 _ (by decide), e0s] at t4
  rw [F04 _ (by decide), hshB, F04 _ (by decide), hshBs] at t5
  rw [F05 _ (by decide), hshB2, F05 _ (by decide), hshB2s] at t6
  have u1 : (c.b + 1) * cnt (bdy c.SB) k ≤ (c.b + 1) * 128 := Nat.mul_le_mul_left _ (hg.hcB k)
  have u2 : c.b * cnt (bdy c.SB) k ≤ c.b * 128 := Nat.mul_le_mul_left _ (hg.hcB k)
  have u3 : (c.b + 1) * cnt (bdy c.SB2) k ≤ (c.b + 1) * 128 :=
    Nat.mul_le_mul_left _ (hg.hcB2 k)
  have u4 : c.b * cnt (bdy c.SB2) k ≤ c.b * 128 := Nat.mul_le_mul_left _ (hg.hcB2 k)
  refine ⟨⟨w6, ok', hfr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, by omega⟩
  · rw [F18 _ (by decide), a2]
  · rw [w2, ind_succ_mem]
  · rw [w1, rankIn_succ]
  · rw [w3, ind_succ_mem]
  · rw [w4, ind_succ_eq]
  · rw [w5, ind_succ_mem]
  · rw [F48 _ (by decide), p1]
  · rw [F48 _ (by decide), p2]
  · rw [F48 _ (by decide), p3]
  · rw [F58 _ (by decide), q1]
  · rw [F58 _ (by decide), q2]
  · rw [F58 _ (by decide), q3]
  · rw [F58 _ (by decide), q4]
  · rw [F68 _ (by decide), r1]
  · rw [F68 _ (by decide), r2]
  · rw [F68 _ (by decide), r3]
  · rw [F68 _ (by decide), r4]
  · intro hx; rw [F78 _ (by decide)]; exact v1 hx
  · intro hx; rw [F78 _ (by decide)]; exact v2 hx
  · intro hx; rw [F78 _ (by decide)]; exact v3 hx


end mainstep

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-! ### Assembly -/

theorem filter_bdy_ne_nil (T : Finset ℕ) (n : ℕ) (hT : T.Nonempty) (hlt : ∀ y ∈ T, y < n) :
    (List.range n).filter (bdy T) ≠ [] := by
  have hm := T.min'_mem hT
  have hb : bdy T (T.min' hT) = true := by
    rw [bdy_iff']
    intro hiff
    have h := hiff.2 hm
    have := T.min'_le _ h.2
    omega
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (hlt _ hm), hb⟩)

theorem stt_eq (c : Ctx) (wn : ℕ) (B1 B2 : Finset (Fin wn)) (x : Fin wn)
    (hSB : c.SB = vs B1) (hSB2 : c.SB2 = vs B2) (hxv : c.xv = x.val)
    (σ t : CutStates wn (2 ^ c.b))
    (hsg : ∀ i, c.sg i = stateNum c.b (σ ⟨min i wn, by omega⟩))
    (ht : ∀ cc, cc ∉ junctionCuts B1 {x} ∪ junctionCuts (B1 ∪ {x}) B2 → t cc = σ cc)
    (hT : c.T0 = Nat.ofDigits (2 ^ c.b)
      (((junctionCuts B1 {x} ∪ junctionCuts (B1 ∪ {x}) B2).sort (· ≤ ·)).map
        fun cc => stateNum c.b (t cc)))
    (i : ℕ) (hi : i < wn + 1) : c.stt i = stateNum c.b (t ⟨i, hi⟩) := by
  have hJl := J_list (junctionCuts B1 {x} ∪ junctionCuts (B1 ∪ {x}) B2)
    (isJ (vs B1) (vs B2) x.val) (fun cc => mem_J B1 B2 x cc)
  have hmap : ((junctionCuts B1 {x} ∪ junctionCuts (B1 ∪ {x}) B2).sort (· ≤ ·)).map
      (fun cc => stateNum c.b (t cc)) =
      ((List.range (wn + 1)).filter (isJ (vs B1) (vs B2) x.val)).map
        (fun i => stateNum c.b (t ⟨min i wn, by omega⟩)) := by
    rw [← hJl, List.map_map]
    apply List.map_congr_left
    intro cc _
    have e : (⟨min cc.val wn, by omega⟩ : Fin (wn + 1)) = cc := Fin.ext (by simp; omega)
    simp only [Function.comp, e]
  have ei : (⟨min i wn, by omega⟩ : Fin (wn + 1)) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
  unfold Ctx.stt
  rw [hSB, hSB2, hxv]
  by_cases hj : isJ (vs B1) (vs B2) x.val i = true
  · rw [if_pos hj, hT, hmap]
    have hp := pop_digit (2 ^ c.b) (by positivity)
      (fun i => stateNum c.b (t ⟨min i wn, by omega⟩)) (isJ (vs B1) (vs B2) x.val) hi hj
      (fun i _ => (stateNum_facts c.b).1 _)
    rw [hp]
    simp only [ei]
  · rw [if_neg hj, hsg]
    have hnot : (⟨i, hi⟩ : Fin (wn + 1)) ∉ junctionCuts B1 {x} ∪ junctionCuts (B1 ∪ {x}) B2 :=
      fun h => hj ((mem_J B1 B2 x ⟨i, hi⟩).1 h)
    rw [ht _ hnot]
    simp only [ei]

section assembly

variable {x : List Bool} {w : ℕ}

/-- The whole program. -/
def scanProg : Prog NR :=
  .seq pInit.comp (.seq (.loop (.lt rC rEn) preBody.comp)
    (.seq pMid.comp (.loop (.lt rC rEn) mainBody.comp)))

/-- The registers the program may write. -/
def SS (q : Reg) : Prop := (102 ≤ q.val ∧ q.val ≤ 109) ∨ 160 ≤ q.val

theorem scan_pure : Pure SS scanProg := by
  have h1 : ∀ i ∈ pInit.wr, (102 ≤ i ∧ i ≤ 109) ∨ 160 ≤ i := by decide
  have h2 : ∀ i ∈ preBody.wr, (102 ≤ i ∧ i ≤ 109) ∨ 160 ≤ i := by decide
  have h3 : ∀ i ∈ pMid.wr, (102 ≤ i ∧ i ≤ 109) ∨ 160 ≤ i := by decide
  have h4 : ∀ i ∈ mainBody.wr, (102 ≤ i ∧ i ≤ 109) ∨ 160 ≤ i := by decide
  exact ⟨comp_pure SS pInit (fun q hq => h1 _ hq), comp_pure SS preBody (fun q hq => h2 _ hq),
    comp_pure SS pMid (fun q hq => h3 _ hq), comp_pure SS mainBody (fun q hq => h4 _ hq)⟩

/-- The constants set up by the initialisation. -/
structure Consts (b j q E0 S0 T0 : ℕ) (s : St NR) : Prop where
  he0 : s.reg e0 = b
  he1 : s.reg e1 = b + 1
  hEn : s.reg rEn = 2 ^ (b + 1)
  hK : s.reg rK = 2 ^ (j + 1) - 1
  hK2 : s.reg rK2 = 2 * (2 ^ (j + 1) - 1)
  hN : s.reg rN = 2 * (2 ^ (j + 1) - 1) + 1
  hM3 : s.reg rM3 = 2 ^ (j + 1) - 1 + 3
  hM1 : s.reg rM1 = 2 ^ (j + 1) - 1 + 1
  hA : s.reg rA = (if q + 1 < 2 * (2 ^ (j + 1) - 1) + 1 then q + 1 else 0)
  h64 : s.reg r64 = 64
  h65 : s.reg (rg 65) = E0
  h66 : s.reg (rg 66) = S0
  h101 : s.reg (rg 101) = T0

theorem Consts.transfer {b j q E0 S0 T0 : ℕ} {s s' : St NR} (h : Consts b j q E0 S0 T0 s)
    (hfr : ∀ r : Reg, r.val ∈ [163, 164, 162, 165, 166, 167, 169, 209, 168, 204, 65, 66, 101] →
      s'.reg r = s.reg r) : Consts b j q E0 S0 T0 s' :=
  ⟨by rw [hfr _ (by decide), h.he0], by rw [hfr _ (by decide), h.he1],
    by rw [hfr _ (by decide), h.hEn], by rw [hfr _ (by decide), h.hK],
    by rw [hfr _ (by decide), h.hK2], by rw [hfr _ (by decide), h.hN],
    by rw [hfr _ (by decide), h.hM3], by rw [hfr _ (by decide), h.hM1],
    by rw [hfr _ (by decide), h.hA], by rw [hfr _ (by decide), h.h64],
    by rw [hfr _ (by decide), h.h65], by rw [hfr _ (by decide), h.h66],
    by rw [hfr _ (by decide), h.h101]⟩

theorem init_term (b j q : ℕ) (S : Finset ℕ) (s : St NR) (hok : RegOK w s)
    (h1 : s.reg (rg 1) = b) (h5 : s.reg (rg 5) = j + 2) (h100 : s.reg (rg 100) = q)
    (hE : 2 ^ (b + 1) + b + 1 < 2 ^ w) (hK : 2 * 2 ^ (j + 1) + 64 < 2 ^ w)
    (hq : q + 1 < 2 ^ w) :
    Terminates x w pInit.comp s
      (fun s1 => Consts b j q (s.reg (rg 65)) (s.reg (rg 66)) (s.reg (rg 101)) s1 ∧
        PreLoop w b S (s.reg (rg 65)) (2 ^ (j + 1) - 1) s1 0 s1)
      (3 * (b + 1) + 3 * (j + 1) + 60) := by
  have hpos : 0 < 2 ^ (b + 1) := by positivity
  refine cmd_term pInit (by decide) s hok ?_ (init_tm s b j h1 h5 (by omega))
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩ :=
    init_spec (x := x) (w := w) s b j q h1 h5 h100 hE hK hq
  refine ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, ?_, ?_, ?_⟩,
    ⟨i14, Cmd.ev_regOK _ (by decide) s hok, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Cmd.ev_frame _ s _ (by decide)
  · exact Cmd.ev_frame _ s _ (by decide)
  · exact Cmd.ev_frame _ s _ (by decide)
  · rw [i11, cnt_zero, pow_zero, Nat.div_one]
  · rw [i12]; simp [ind]
  · rw [i13, rankIn_zero]
  · rw [i15]; exact pre_init S _
  · rw [i15]
  · rw [i15]
  · rw [i15]

theorem pre_term (b j q : ℕ) (S : Finset ℕ) (E0 S0 T0 : ℕ)
    (hE0 : E0 = Nat.ofDigits (2 ^ (b + 1)) ((List.range (2 ^ (b + 1))).filter (bdy S)))
    (hne : (List.range (2 ^ (b + 1))).filter (bdy S) ≠ [])
    (hw : 2 * 2 ^ (b + 1) + (2 ^ (j + 1) - 1) + 3 < 2 ^ w) (s1 : St NR)
    (h : Consts b j q E0 S0 T0 s1 ∧ PreLoop w b S E0 (2 ^ (j + 1) - 1) s1 0 s1) :
    Terminates x w (.loop (.lt rC rEn) preBody.comp) s1
      (fun s2 => Consts b j q E0 S0 T0 s2 ∧ RegOK w s2 ∧
        PreInv S (2 ^ (j + 1) - 1) (2 ^ (b + 1)) (preOf s2) ∧ (preOf s2).P ≤ 2 ^ (b + 1))
      ((2 ^ (b + 1) + 1) * (6 * (b + 1) + 50 + 1)) := by
  obtain ⟨hc, hl⟩ := h
  have hsub : ∀ i ∈ [163, 164, 162, 165, 166, 167, 169, 209, 168, 204, 65, 66, 101],
      i ∉ preBody.wr := by decide
  have key := loop_cmd (x := x) (w := w) preBody (by decide)
    (PreLoop w b S E0 (2 ^ (j + 1) - 1) s1) rC rEn (2 ^ (b + 1)) (6 * (b + 1) + 50)
    (fun k s hI => ⟨hI.hC, by rw [hI.hfr _ (by decide), hc.hEn], hI.hok⟩)
    (fun k s hk hI => pre_loop_step b S E0 (2 ^ (j + 1) - 1) s1 hE0 hne hc.he1 hc.hM3 hw k hk s hI)
    s1 hl
  exact key.mono (fun s2 hI => ⟨hc.transfer (fun r hr => hI.hfr r (hsub _ hr)), hI.hok,
    hI.hpre, hI.hPb⟩) le_rfl

end assembly

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

/-- The data of the main scan, read off the state after the pre-pass. -/
def mkCtx (b : ℕ) (S SB SB2 : Finset ℕ) (xv j q E0 S0 T0 : ℕ) (sg : ℕ → ℕ) (s2 : St NR) : Ctx :=
  { b := b, S := S, SB := SB, SB2 := SB2, xv := xv, kk := 2 ^ (j + 1) - 1,
    N := 2 * (2 ^ (j + 1) - 1) + 1,
    a := if q + 1 < 2 * (2 ^ (j + 1) - 1) + 1 then q + 1 else 0,
    sp := if s2.reg rnR = 64 ∧ s2.reg rfd = 1 then 1 else 0,
    P := s2.reg rP, Q := s2.reg rP + n1Of s2, R := s2.reg rR, n1 := n1Of s2,
    d1 := n1Of s2 + (2 * (2 ^ (j + 1) - 1) + 1 - (s2.reg rR - s2.reg rP)),
    RP := s2.reg rR - s2.reg rP, E0 := E0, S0 := S0, T0 := T0, sg := sg }

/-- The mathematical part of the postcondition. -/
def PostMath (b wn : ℕ) (B1 B2 : Finset (Fin wn)) (xx : Fin wn) (σ : CutStates wn (2 ^ b))
    (T0 : ℕ) (s' : St NR) : Prop :=
  s'.reg (rg 102) = xx.val ∧
  s'.reg (rg 105) = Nat.ofDigits (2 ^ (b + 1)) (endCuts B1) ∧
  s'.reg (rg 107) = Nat.ofDigits (2 ^ (b + 1)) (endCuts B2) ∧
  s'.reg (rg 109) = (junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2).card ∧
  (∀ t : CutStates wn (2 ^ b),
    (∀ c, c ∉ junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2 → t c = σ c) →
    T0 = Nat.ofDigits (2 ^ b)
      (((junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2).sort (· ≤ ·)).map fun c =>
        stateNum b (t c)) →
    s'.reg (rg 103) = stateNum b (t xx.castSucc) ∧
    s'.reg (rg 104) = stateNum b (t xx.succ) ∧
    s'.reg (rg 106) = Nat.ofDigits (2 ^ b)
      ((endCuts B1).map fun c => stateNum b (t ⟨min c wn, by omega⟩)) ∧
    s'.reg (rg 108) = Nat.ofDigits (2 ^ b)
      ((endCuts B2).map fun c => stateNum b (t ⟨min c wn, by omega⟩)))

section final

variable {x : List Bool} {w : ℕ}

theorem mid_main (b w wn : ℕ) (hb : 1 ≤ b) (hwn : wn + 1 = 2 ^ (b + 1)) (hw0 : 0 < wn)
    (hw : (b + 1) * 130 ≤ w) (j q : ℕ) (X : Finset (Fin wn)) (σ : CutStates wn (2 ^ b))
    (hX : InLevel (j + 2) X) (hq : q < X.card) (E0 S0 T0 : ℕ)
    (hE0 : E0 = Nat.ofDigits (2 ^ (b + 1)) (endCuts X))
    (hS0 : S0 = Nat.ofDigits (2 ^ b)
      ((endCuts X).map fun c => stateNum b (σ ⟨min c wn, by omega⟩)))
    (s2 : St NR) (hc : Consts b j q E0 S0 T0 s2) (hok : RegOK w s2)
    (hpre : PreInv (vs X) (2 ^ (j + 1) - 1) (2 ^ (b + 1)) (preOf s2))
    (hPb : (preOf s2).P ≤ 2 ^ (b + 1)) :
    Terminates x w (.seq pMid.comp (.loop (.lt rC rEn) mainBody.comp)) s2
      (PostMath b wn (childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) q)
        (childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) (q + (2 ^ (j + 1) - 1)))
        (ordC wn hw0 X q) σ T0)
      (60 + (2 ^ (b + 1) + 1) * (1800 * (b + 1) + 1)) := by
  have hNc : X.card = 2 * (2 ^ (j + 1) - 1) + 1 := by
    have h1 := hX.1
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have h3 : 0 < 2 ^ (j + 1) := by positivity
    omega
  have hXle : X.card ≤ wn := by simpa using Finset.card_le_univ X
  have hposb : 0 < 2 ^ (b + 1) := by positivity
  have hposj : 0 < 2 ^ (j + 1) := by positivity
  have h32 : 32 * 2 ^ (b + 1) ≤ 2 ^ w := by
    have h1 : b + 6 ≤ w := by omega
    have h2 : 2 ^ (b + 6) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 2 ^ (b + 6) = 32 * 2 ^ (b + 1) := by ring
    omega
  have hS : ∀ y ∈ vs X, y + 1 < 2 ^ (b + 1) := fun y hy => by
    have := lt_of_mem_vs hy; omega
  have hPb' : s2.reg rP ≤ 2 ^ (b + 1) := hPb
  have hn1le : n1Of s2 ≤ 2 ^ (j + 1) - 1 + 1 := by
    unfold n1Of; rw [hc.hM1]; exact Nat.sub_le _ _
  have hrk : ∀ p, rankF (if s2.reg rnR = 64 ∧ s2.reg rfd = 1 then 1 else 0) p
      (rankIn (vs X) p) (s2.reg rP) (s2.reg rP + n1Of s2) (s2.reg rR) (n1Of s2)
      (n1Of s2 + (2 * (2 ^ (j + 1) - 1) + 1 - (s2.reg rR - s2.reg rP)))
      (s2.reg rR - s2.reg rP) = rankN (vs X) p := fun p =>
    split_consts (vs X) (2 ^ (j + 1) - 1) (2 ^ (b + 1)) (2 * (2 ^ (j + 1) - 1) + 1) (preOf s2)
      hpre hS (by unfold halfCard; rw [vs_card, hNc]; omega) (by rw [vs_card, hNc])
      _ _ rfl (by unfold n1Of; rw [hc.hM1]; rfl) p
  have hpc := pieces_of wn hw0 j q X hX hq _ _ _ _ _ _ _ _ rfl hrk
  have hcB1 := ((ordC_balanced wn hw0 j X hX).2 q).2
  have hcB2 := ((ordC_balanced wn hw0 j X hX).2 (q + (2 ^ (j + 1) - 1))).2
  generalize childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) q = B1 at hpc hcB1 ⊢
  generalize childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) (q + (2 ^ (j + 1) - 1)) = B2
    at hpc hcB2 ⊢
  generalize ordC wn hw0 X q = xx at hpc ⊢
  rw [hNc] at hpc
  have hecX : endCuts X = (List.range (2 ^ (b + 1))).filter (bdy (vs X)) := by
    rw [endCuts_eq, hwn]
  have hg : Good (mkCtx b (vs X) (vs B1) (vs B2) xx.val j q E0 S0 T0
      (fun i => stateNum b (σ ⟨min i wn, by omega⟩)) s2) w :=
    { hb := hb
      hpc := hpc
      hE0 := by
        show E0 = Nat.ofDigits (2 ^ (b + 1)) ((List.range (2 ^ (b + 1))).filter (bdy (vs X)))
        rw [hE0, hecX]
      hne := by
        show (List.range (2 ^ (b + 1))).filter (bdy (vs X)) ≠ []
        exact filter_bdy_ne_nil (vs X) _
          (Finset.card_pos.1 (by rw [vs_card, hNc]; omega)) (fun y hy => by
            have := lt_of_mem_vs hy; omega)
      hS0 := by
        show S0 = Nat.ofDigits (2 ^ b) (((List.range (2 ^ (b + 1))).filter (bdy (vs X))).map
          fun i => stateNum b (σ ⟨min i wn, by omega⟩))
        rw [hS0, hecX]
      hsg := fun i => (stateNum_facts b).1 _
      hcB := fun k => cnt_bdy_le (vs B1) hcB1 k
      hcB2 := fun k => cnt_bdy_le (vs B2) hcB2 k
      hN := by show 2 * (2 ^ (j + 1) - 1) + 1 ≤ 2 ^ (b + 1); omega
      hn1 := by show n1Of s2 ≤ 2 ^ (b + 1); omega
      hd1 := by
        show n1Of s2 + (2 * (2 ^ (j + 1) - 1) + 1 - (s2.reg rR - s2.reg rP)) ≤ 2 * 2 ^ (b + 1)
        omega
      hw := hw }
  have hfd : s2.reg rfd = 0 ∨ s2.reg rfd = 1 := by
    rcases hpre.hfd with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  have hmid : Terminates x w pMid.comp s2
      (fun s3 => MainConst (mkCtx b (vs X) (vs B1) (vs B2) xx.val j q E0 S0 T0
          (fun i => stateNum b (σ ⟨min i wn, by omega⟩)) s2) s3 ∧
        MainLoop w (mkCtx b (vs X) (vs B1) (vs B2) xx.val j q E0 S0 T0
          (fun i => stateNum b (σ ⟨min i wn, by omega⟩)) s2) s3 0 s3 ∧
        s3.reg rEn = 2 ^ (b + 1)) 60 := by
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
      m19, m20, m21, m22, m23, m24, m25, m26⟩ := mid_spec (x := x) (w := w) s2 hc.h64 hfd
        (by rw [hc.hM1]; omega) (by rw [hc.hN, hc.hM1]; omega) (by omega)
    have fr : ∀ r : Reg, r.val ∉ pMid.wr → (pMid.ev x w s2).reg r = s2.reg r :=
      fun r hr => Cmd.ev_frame _ s2 r hr
    refine cmd_term pMid (by decide) s2 hok ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, m1, ?_, m3, ?_, m2, ?_, m5⟩,
      ⟨m14, Cmd.ev_regOK _ (by decide) s2 hok, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (Nat.not_lt_zero _),
        fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
      (mid_tm s2)
    · rw [fr _ (by decide)]; exact hc.he0
    · rw [fr _ (by decide)]; exact hc.he1
    · rw [fr _ (by decide)]; exact hc.hK
    · rw [fr _ (by decide)]; exact hc.hK2
    · rw [fr _ (by decide)]; exact hc.hN
    · rw [fr _ (by decide)]; exact hc.hA
    · exact fr _ (by decide)
    · exact fr _ (by decide)
    · rw [m4, hc.hN]; rfl
    · rw [m6, hc.h65, cnt_zero, pow_zero, Nat.div_one]; rfl
    · rw [m9]; simp [ind]
    · rw [m13, rankIn_zero]
    · rw [m10]; simp [ind]
    · rw [m11]; simp [ind]
    · rw [m12]; simp [ind]
    · rw [m7, hc.h66, cnt_zero, pow_zero, Nat.div_one]; rfl
    · rw [m8, hc.h101, cnt_zero, pow_zero, Nat.div_one]; rfl
    · rw [m22, cnt_zero]
    · rw [m18, acc_zero]
    · rw [m23, cnt_zero, Nat.mul_zero]
    · rw [m19, acc_zero]
    · rw [m24, cnt_zero, Nat.mul_zero]
    · rw [m20, acc_zero]
    · rw [m25, cnt_zero, Nat.mul_zero]
    · rw [m21, acc_zero]
    · rw [m26, cnt_zero, Nat.mul_zero]
    · rw [fr _ (by decide)]; exact hc.hEn
  refine Terminates.seq hmid (fun s3 h3 => ?_)
  obtain ⟨hmc, hml, hen⟩ := h3
  have key := loop_cmd (x := x) (w := w) mainBody (by decide)
    (MainLoop w (mkCtx b (vs X) (vs B1) (vs B2) xx.val j q E0 S0 T0
      (fun i => stateNum b (σ ⟨min i wn, by omega⟩)) s2) s3) rC rEn (2 ^ (b + 1))
    (1800 * (b + 1))
    (fun k s hI => ⟨hI.hC, by rw [hI.hfr _ (by decide), hen], hI.hok⟩)
    (fun k s hk hI => main_step _ hg s3 hmc k hk s hI) s3 hml
  refine key.mono (fun s4 hI => ?_) le_rfl
  have hxlt : xx.val < 2 ^ (b + 1) := by have := xx.isLt; omega
  have hJl := J_list (junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2)
    (isJ (vs B1) (vs B2) xx.val) (fun cc => mem_J B1 B2 xx cc)
  have hec1 : endCuts B1 = (List.range (2 ^ (b + 1))).filter (bdy (vs B1)) := by
    rw [endCuts_eq, hwn]
  have hec2 : endCuts B2 = (List.range (2 ^ (b + 1))).filter (bdy (vs B2)) := by
    rw [endCuts_eq, hwn]
  refine ⟨hI.h102 hxlt, ?_, ?_, ?_, ?_⟩
  · rw [hI.h105, hec1]
    show Nat.ofDigits (2 ^ (b + 1))
      (((List.range (2 ^ (b + 1))).filter (bdy (vs B1))).map id) = _
    rw [List.map_id]
  · rw [hI.h107, hec2]
    show Nat.ofDigits (2 ^ (b + 1))
      (((List.range (2 ^ (b + 1))).filter (bdy (vs B2))).map id) = _
    rw [List.map_id]
  · rw [hI.h109]
    have hcard : (junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2).card =
        (((junctionCuts B1 {xx} ∪ junctionCuts (B1 ∪ {xx}) B2).sort (· ≤ ·)).map
          fun c => c.val).length := by simp
    have hlen : ((List.range (wn + 1)).filter (isJ (vs B1) (vs B2) xx.val)).length =
        cnt (isJ (vs B1) (vs B2) xx.val) (2 ^ (b + 1)) := by rw [hwn]; rfl
    rw [hcard, hJl, hlen]
    rfl
  · intro t ht hT
    have hst := stt_eq (mkCtx b (vs X) (vs B1) (vs B2) xx.val j q E0 S0 T0
      (fun i => stateNum b (σ ⟨min i wn, by omega⟩)) s2) wn B1 B2 xx rfl rfl rfl σ t
      (fun i => rfl) ht hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hI.h103 hxlt]
      exact hst xx.val (by omega)
    · rw [hI.h104 (by show xx.val + 1 < 2 ^ (b + 1); omega)]
      exact hst (xx.val + 1) (by omega)
    · rw [hI.h106, hec1]
      show Nat.ofDigits (2 ^ b) (((List.range (2 ^ (b + 1))).filter (bdy (vs B1))).map _) = _
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi' : i < wn + 1 := by
        rw [hwn]; exact List.mem_range.1 (List.mem_filter.1 hi).1
      have ei : (⟨min i wn, by omega⟩ : Fin (wn + 1)) = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
      rw [hst i hi', ei]
      rfl
    · rw [hI.h108, hec2]
      show Nat.ofDigits (2 ^ b) (((List.range (2 ^ (b + 1))).filter (bdy (vs B2))).map _) = _
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi' : i < wn + 1 := by
        rw [hwn]; exact List.mem_range.1 (List.mem_filter.1 hi).1
      have ei : (⟨min i wn, by omega⟩ : Fin (wn + 1)) = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
      rw [hst i hi', ei]
      rfl

end final

end CatalyticNC2.SolCutScan

namespace CatalyticNC2.SolCutScan

section general

theorem time_arith (b j : ℕ) (hjb : j + 1 ≤ b) (hb : 1 ≤ b) :
    3 * (b + 1) + 3 * (j + 1) + 60 + ((2 ^ (b + 1) + 1) * (6 * (b + 1) + 50 + 1) +
      (60 + (2 ^ (b + 1) + 1) * (1800 * (b + 1) + 1))) ≤ 6000 * 2 ^ b * 2 ^ b := by
  have hpb : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h4 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hbY : b < 2 ^ b := Nat.lt_two_pow_self
  rw [hpb]
  have hA : (2 * 2 ^ b + 1) * (6 * (b + 1) + 50 + 1) ≤ (2 * 2 ^ b + 1) * (6 * 2 ^ b + 51) :=
    Nat.mul_le_mul_left _ (by omega)
  have hB : (2 * 2 ^ b + 1) * (1800 * (b + 1) + 1) ≤ (2 * 2 ^ b + 1) * (1800 * 2 ^ b + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e1 : (2 * 2 ^ b + 1) * (6 * 2 ^ b + 51) = 12 * (2 ^ b * 2 ^ b) + 108 * 2 ^ b + 51 := by
    ring
  have e2 : (2 * 2 ^ b + 1) * (1800 * 2 ^ b + 1) =
      3600 * (2 ^ b * 2 ^ b) + 1802 * 2 ^ b + 1 := by ring
  have e3 : 6000 * 2 ^ b * 2 ^ b = 6000 * (2 ^ b * 2 ^ b) := by ring
  have hYY : 2 * 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ h4
  rw [e3]
  rw [e1] at hA
  rw [e2] at hB
  generalize (2 * 2 ^ b + 1) * (6 * (b + 1) + 50 + 1) = P1 at hA ⊢
  generalize (2 * 2 ^ b + 1) * (1800 * (b + 1) + 1) = P2 at hB ⊢
  generalize 2 ^ b * 2 ^ b = YY at hA hB hYY ⊢
  generalize 2 ^ b = Y at hA hB hYY h4 hbY ⊢
  omega


variable {x : List Bool} {w : ℕ}

theorem scan_general (b w wn : ℕ) (hb : 1 ≤ b) (hwn : wn + 1 = 2 ^ (b + 1)) (hw0 : 0 < wn)
    (hw : (b + 1) * 130 ≤ w) (j q : ℕ) (X : Finset (Fin wn)) (σ : CutStates wn (2 ^ b))
    (hX : InLevel (j + 2) X) (hq : q < X.card) (s : St NR) (hok : RegOK w s)
    (h1 : s.reg (rg 1) = b) (h5 : s.reg (rg 5) = j + 2)
    (h65 : s.reg (rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X))
    (h66 : s.reg (rg 66) = Nat.ofDigits (2 ^ b)
      ((endCuts X).map fun c => stateNum b (σ ⟨min c wn, by omega⟩)))
    (h100 : s.reg (rg 100) = q) :
    Terminates x w scanProg s
      (fun s' => PostMath b wn (childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) q)
          (childArc (ordC wn hw0 X) X.card (2 ^ (j + 1) - 1) (q + (2 ^ (j + 1) - 1)))
          (ordC wn hw0 X q) σ (s.reg (rg 101)) s' ∧ PFrame SS s s' ∧ RegOK w s')
      (6000 * 2 ^ b * 2 ^ b) := by
  have hNc : X.card = 2 * (2 ^ (j + 1) - 1) + 1 := by
    have h1 := hX.1
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have h3 : 0 < 2 ^ (j + 1) := by positivity
    omega
  have hXle : X.card ≤ wn := by simpa using Finset.card_le_univ X
  have hposb : 0 < 2 ^ b := by positivity
  have hposj : 0 < 2 ^ (j + 1) := by positivity
  have hpb : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h4 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h32 : 32 * 2 ^ (b + 1) ≤ 2 ^ w := by
    have h1 : b + 6 ≤ w := by omega
    have h2 : 2 ^ (b + 6) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 2 ^ (b + 6) = 32 * 2 ^ (b + 1) := by ring
    omega
  have hjb : j + 1 ≤ b := by
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have h3 : 2 ^ (j + 2) ≤ 2 ^ (b + 1) := by omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hbY : b < 2 ^ b := Nat.lt_two_pow_self
  have hecX : endCuts X = (List.range (2 ^ (b + 1))).filter (bdy (vs X)) := by
    rw [endCuts_eq, hwn]
  have hne : (List.range (2 ^ (b + 1))).filter (bdy (vs X)) ≠ [] :=
    filter_bdy_ne_nil (vs X) _ (Finset.card_pos.1 (by rw [vs_card, hNc]; omega))
      (fun y hy => by have := lt_of_mem_vs hy; omega)
  have core := Terminates.seq
    (init_term (x := x) (w := w) b j q (vs X) s hok h1 h5 h100 (by omega) (by omega) (by omega))
    (fun s1 hs1 => Terminates.seq
      (pre_term b j q (vs X) _ _ _ (by rw [h65, hecX]) hne (by omega) s1 hs1)
      (fun s2 hs2 => mid_main b w wn hb hwn hw0 hw j q X σ hX hq _ _ _ h65 h66 s2 hs2.1
        hs2.2.1 hs2.2.2.1 hs2.2.2.2))
  refine (term_pframe scan_pure core).mono (fun s' h => ⟨h.1, h.2.1, h.2.2 hok⟩) ?_
  exact time_arith b j hjb hb

end general

end CatalyticNC2.SolCutScan

theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (j q : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1)))
            (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)),
            InLevel (j + 2) X → q < X.card →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 5) = j + 2 →
              s.reg (CatalyticMatching.Impl.rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
              s.reg (CatalyticMatching.Impl.rg 66) =
                Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
                  stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
              s.reg (CatalyticMatching.Impl.rg 100) = q →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 102) = (ordAlg b X q).val ∧
                  s'.reg (CatalyticMatching.Impl.rg 105) =
                    Nat.ofDigits (2 ^ (b + 1))
                      (endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)) ∧
                  s'.reg (CatalyticMatching.Impl.rg 107) =
                    Nat.ofDigits (2 ^ (b + 1))
                      (endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                        (q + (2 ^ (j + 1) - 1)))) ∧
                  s'.reg (CatalyticMatching.Impl.rg 109) =
                    (junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                        {ordAlg b X q} ∪
                      junctionCuts
                        (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                        (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                          (q + (2 ^ (j + 1) - 1)))).card ∧
                  (∀ t : CutStates (2 ^ (b + 1) - 1) (2 ^ b),
                    (∀ c, c ∉ junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                          {ordAlg b X q} ∪
                        junctionCuts
                          (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                          (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                            (q + (2 ^ (j + 1) - 1))) → t c = σ c) →
                    s.reg (CatalyticMatching.Impl.rg 101) =
                      Nat.ofDigits (2 ^ b)
                        (((junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                            {ordAlg b X q} ∪
                          junctionCuts
                            (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                            (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                              (q + (2 ^ (j + 1) - 1)))).sort (· ≤ ·)).map fun c =>
                          stateNum b (t c)) →
                    s'.reg (CatalyticMatching.Impl.rg 103) =
                      stateNum b (t (ordAlg b X q).castSucc) ∧
                    s'.reg (CatalyticMatching.Impl.rg 104) =
                      stateNum b (t (ordAlg b X q).succ) ∧
                    s'.reg (CatalyticMatching.Impl.rg 106) =
                      Nat.ofDigits (2 ^ b)
                        ((endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)).map
                          fun c => stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) ∧
                    s'.reg (CatalyticMatching.Impl.rg 108) =
                      Nat.ofDigits (2 ^ b)
                        ((endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                            (q + (2 ^ (j + 1) - 1)))).map
                          fun c => stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩))) ∧
                  (∀ r : CatalyticMatching.Impl.Reg, r.val < 160 →
                    (r.val < 102 ∨ 109 < r.val) → s'.reg r = s.reg r) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by
  refine ⟨CatalyticNC2.SolCutScan.scanProg, 130, 7, ?_⟩
  intro pre I hI b L w hb j q X σ hX hq s hcs h5 h65 h66 h100
  obtain ⟨hok, c0, c1, c2, c3, c4, c5, c6, c7⟩ := hcs
  have hlb : 1 ≤ logBudget (pre ++ I.encode).length := by unfold logBudget; omega
  have hw : (b + 1) * 130 ≤ w := by
    have : 130 * (1 + b) ≤
        130 * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 4 ≤ 2 ^ (b + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key := CatalyticNC2.SolCutScan.scan_general (x := pre ++ I.encode) b w (2 ^ (b + 1) - 1)
    hb (by omega) (by omega) hw j q X σ hX hq s hok c1 h5 h65 h66 h100
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨m1, m2, m3, m4, m5⟩, hf, hr⟩
    refine ⟨m1, m2, m3, m4, m5,
      fun r hr1 hr2 => hf.1 r (by unfold CatalyticNC2.SolCutScan.SS; omega), hf.2.1, hf.2.2.1,
      hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c7⟩
    · rw [hf.1 _ (by unfold CatalyticNC2.SolCutScan.SS; decide), c0]
    · rw [hf.1 _ (by unfold CatalyticNC2.SolCutScan.SS; decide), c1]
    · rw [hf.1 _ (by unfold CatalyticNC2.SolCutScan.SS; decide), c2]
    · rw [hf.1 _ (by unfold CatalyticNC2.SolCutScan.SS; decide), c3]
    · rw [hf.2.2.2.1]; exact c4
    · rw [hf.2.2.2.2]; exact c5
    · rw [hf.2.1]; exact c6
  · have hlen : 4 ≤ (pre ++ I.encode).length := by
      simp [Instance.encode, unary]; omega
    have hY : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h5 : 4 ≤ (L + 1) * (pre ++ I.encode).length :=
      le_trans hlen (Nat.le_mul_of_pos_left _ (by omega))
    have h6 : (4 * 2 ^ b) ^ 7 ≤ ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ 7 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h5) 7
    have h7 : (4 * 2 ^ b) ^ 7 = 16384 * (2 ^ b) ^ 7 := by ring
    have h8 : 2 ^ b * 2 ^ b ≤ (2 ^ b) ^ 7 := by
      calc 2 ^ b * 2 ^ b = (2 ^ b) ^ 2 := by ring
        _ ≤ (2 ^ b) ^ 7 := Nat.pow_le_pow_right hY (by norm_num)
    calc 6000 * 2 ^ b * 2 ^ b = 6000 * (2 ^ b * 2 ^ b) := by ring
      _ ≤ 16384 * (2 ^ b) ^ 7 := Nat.mul_le_mul (by norm_num) h8
      _ = (4 * 2 ^ b) ^ 7 := h7.symm
      _ ≤ _ := h6
