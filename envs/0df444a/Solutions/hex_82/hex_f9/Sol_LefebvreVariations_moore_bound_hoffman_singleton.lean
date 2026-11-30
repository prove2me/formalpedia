-- Prove2me | solution 1 for LefebvreVariations.moore_bound_hoffman_singleton
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:11:17.837455+00:00
-- url     : https://prove2.me/submissions/b5cbcae7-6354-45ac-b7a6-3bfe54e0747e

import Mathlib

/-! Graphs on `Fin n` given by adjacency bitmasks, with kernel-checked degree and girth facts. -/

namespace MaskGraph

open SimpleGraph

/-- `allLT n p` is `p 0 && … && p (n-1)`, by structural recursion (fast in the kernel). -/
def allLT : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allLT k p && p k

theorem allLT_spec : ∀ {n : ℕ} {p : ℕ → Bool}, allLT n p = true → ∀ i < n, p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, p, h, i, hi => by
    simp only [allLT, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allLT_spec h.1 i hi
    · exact h.2

/-- Number of `i < n` with `p i`. -/
def cnt : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, p => cnt k p + if p k then 1 else 0

theorem cnt_spec (p : ℕ → Bool) : ∀ n, cnt n p = ∑ i ∈ Finset.range n, if p i then 1 else 0
  | 0 => rfl
  | k + 1 => by rw [Finset.sum_range_succ, ← cnt_spec p k]; rfl

/-- Neighbourhood bitmask of `v`. -/
def nb (masks : List ℕ) (v : ℕ) : ℕ := masks.getD v 0

def adj (masks : List ℕ) (u v : ℕ) : Bool := (nb masks u).testBit v

def symOK (n : ℕ) (masks : List ℕ) : Bool :=
  allLT n fun u => allLT n fun v => adj masks u v == adj masks v u

def loopOK (n : ℕ) (masks : List ℕ) : Bool := allLT n fun v => !adj masks v v

/-- Adjacent vertices have no common neighbour. -/
def triOK (n : ℕ) (masks : List ℕ) : Bool :=
  allLT n fun u => allLT n fun v => !adj masks u v || (nb masks u &&& nb masks v) == 0

/-- Distinct vertices have at most one common neighbour: the AND of their masks is `0` or a power of two. -/
def sqOK (n : ℕ) (masks : List ℕ) : Bool :=
  allLT n fun u => allLT n fun w =>
    u == w || (nb masks u &&& nb masks w) == 0 ||
      (nb masks u &&& nb masks w) == 2 ^ Nat.log2 (nb masks u &&& nb masks w)

def degOK (n : ℕ) (masks : List ℕ) (k : ℕ) : Bool := allLT n fun v => cnt n (adj masks v) == k

variable {n : ℕ} {masks : List ℕ}

def graph (n : ℕ) (masks : List ℕ) (hs : symOK n masks = true) (hl : loopOK n masks = true) :
    SimpleGraph (Fin n) where
  Adj u v := adj masks u.val v.val = true
  symm := ⟨fun (u v : Fin n) (h : adj masks u.val v.val = true) => by
    have := allLT_spec (allLT_spec hs u.val u.isLt) v.val v.isLt
    simp only [beq_iff_eq] at this
    rw [← this]; exact h⟩
  loopless := ⟨fun v h => by
    have := allLT_spec hl v.val v.isLt
    simp_all⟩

instance (hs : symOK n masks = true) (hl : loopOK n masks = true) :
    DecidableRel (graph n masks hs hl).Adj :=
  fun u v => inferInstanceAs (Decidable (adj masks u.val v.val = true))

variable {hs : symOK n masks = true} {hl : loopOK n masks = true}

theorem degree_eq (v : Fin n) : (graph n masks hs hl).degree v = cnt n (adj masks v.val) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter, cnt_spec,
    ← Fin.sum_univ_eq_sum_range (fun i => if adj masks v.val i then 1 else 0) n]
  rfl

theorem regular {k : ℕ} (hd : degOK n masks k = true) (v : Fin n) :
    (graph n masks hs hl).degree v = k := by
  rw [degree_eq]
  simpa using allLT_spec hd v.val v.isLt

theorem bit_of_adj {u v : Fin n} (h : (graph n masks hs hl).Adj u v) :
    (nb masks u.val).testBit v.val = true := h

theorem no_tri (ht : triOK n masks = true) {a b c : Fin n} (h1 : (graph n masks hs hl).Adj a b)
    (h2 : (graph n masks hs hl).Adj b c) (h3 : (graph n masks hs hl).Adj c a) : False := by
  have hc := allLT_spec (allLT_spec ht a.val a.isLt) b.val b.isLt
  have hac := bit_of_adj h3.symm
  have hbc := bit_of_adj h2
  have h1' : adj masks a.val b.val = true := h1
  simp only [h1', Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  have := Nat.testBit_land (nb masks a.val) (nb masks b.val) c.val
  rw [hc, hac, hbc, Nat.zero_testBit] at this
  simp at this

theorem no_sq (hq : sqOK n masks = true) {a b c d : Fin n} (h1 : (graph n masks hs hl).Adj a b)
    (h2 : (graph n masks hs hl).Adj b c) (h3 : (graph n masks hs hl).Adj c d)
    (h4 : (graph n masks hs hl).Adj d a) (hac : a ≠ c) : b = d := by
  have hc := allLT_spec (allLT_spec hq a.val a.isLt) c.val c.isLt
  have hne : (a.val == c.val) = false := by simpa using Fin.val_ne_of_ne hac
  rw [hne, Bool.false_or] at hc
  have hb : (nb masks a.val &&& nb masks c.val).testBit b.val = true := by
    rw [Nat.testBit_land, bit_of_adj h1, bit_of_adj h2.symm]; rfl
  have hd : (nb masks a.val &&& nb masks c.val).testBit d.val = true := by
    rw [Nat.testBit_land, bit_of_adj h4.symm, bit_of_adj h3]; rfl
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with h0 | hp
  · rw [h0, Nat.zero_testBit] at hb; exact absurd hb (by simp)
  · rw [hp, Nat.testBit_two_pow] at hb hd
    simp only [decide_eq_true_eq] at hb hd
    exact Fin.ext (hb.symm.trans hd)

theorem five_le_length (ht : triOK n masks = true) (hq : sqOK n masks = true) {a : Fin n}
    (w : (graph n masks hs hl).Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h3 := hw.three_le_length
  rcases w with _ | ⟨h1, w⟩
  · simp at h3
  rcases w with _ | ⟨h2, w⟩
  · simp at h3
  rcases w with _ | ⟨h3', w⟩
  · simp at h3
  rcases w with _ | ⟨h4, w⟩
  · exact (no_tri ht h1 h2 h3').elim
  rcases w with _ | ⟨h5, w⟩
  · have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact (hnd.1.2.1 (no_sq hq h1 h2 h3' h4 (Ne.symm hnd.2.1.2))).elim
  · simp only [Walk.length_cons]; omega

/-- Girth is 5 once 3- and 4-cycles are excluded and a 5-cycle is given. -/
theorem girth_eq_five (ht : triOK n masks = true) (hq : sqOK n masks = true) {a : Fin n}
    (w : (graph n masks hs hl).Walk a a) (hw : w.IsCycle) (h5 : w.length = 5) :
    (graph n masks hs hl).girth = 5 := by
  have he : (graph n masks hs hl).egirth = 5 := by
    refine le_antisymm ?_ (le_egirth.mpr fun b w' hw' => ?_)
    · have := egirth_le_length hw; rw [h5] at this; exact_mod_cast this
    · exact_mod_cast five_le_length ht hq w' hw'
  simp [girth, he]

/-- Girth is 5 given a pentagon `a b c d e` on distinct vertices. -/
theorem girth_eq_five_of_pentagon (ht : triOK n masks = true) (hq : sqOK n masks = true)
    {a b c d e : Fin n} (h1 : (graph n masks hs hl).Adj a b) (h2 : (graph n masks hs hl).Adj b c)
    (h3 : (graph n masks hs hl).Adj c d) (h4 : (graph n masks hs hl).Adj d e)
    (h5 : (graph n masks hs hl).Adj e a) (hnd : [a, b, c, d, e].Nodup) :
    (graph n masks hs hl).girth = 5 := by
  let w : (graph n masks hs hl).Walk a a := .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
  refine girth_eq_five ht hq w ?_ rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, Sym2.eq_iff]
    grind
  · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    grind

end MaskGraph

namespace HoffmanSingletonMoore

open MaskGraph

/-- `P_h(i) = 5h + i`, `Q_j(i) = 25 + 5j + i` (`h, i, j < 5`); `P_h(i) ~ P_h(i+1)`, `Q_j(i) ~ Q_j(i+2)`,
`P_h(i) ~ Q_j(h*j+i)`, indices mod 5. Entry `v` is the neighbourhood bitmask of `v`. -/
def M : List ℕ := [36319350751250, 72638701502469, 145277403004938, 290554806009876, 581109612019721,
  571885666435648, 53055798116512, 72026735771968, 142988319654528, 285943353311520, 284228084320256,
  567391016719360, 44066498684928, 88099711373312, 142114562253824, 158407017955328, 282729174433792,
  565425062871040, 40134590988288, 79204029071360, 75058900893696, 150084483284992, 299103814680576,
  564122768900096, 37529970540544, 403735585, 807471170, 574754948, 109322504, 218645008, 12887138817,
  25774276642, 18262524996, 3238037640, 6443569424, 412321581313, 824642146818, 584132403236,
  103080411208, 206160790672, 13194148003969, 26388295976194, 18691698985476, 3298537508904,
  6597074002000, 422212482109505, 844424931713154, 598134327656708, 105553120527880, 211106241054768]

theorem hs : symOK 50 M = true := by decide +kernel
theorem hl : loopOK 50 M = true := by decide +kernel
theorem ht : triOK 50 M = true := by decide +kernel
theorem hq : sqOK 50 M = true := by decide +kernel
theorem hd : degOK 50 M 7 = true := by decide +kernel

abbrev G : SimpleGraph (Fin 50) := graph 50 M hs hl

end HoffmanSingletonMoore

open HoffmanSingletonMoore MaskGraph in
theorem solution :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      (∀ v : Fin n, G.degree v = 7) ∧
      G.girth = 5 ∧
      n ≤ 1 + 7 * ∑ i ∈ Finset.range ((5 - 1) / 2), (7 - 1) ^ i :=
  ⟨50, G, inferInstance, regular hd, girth_eq_five_of_pentagon ht hq (a := 0) (b := 1) (c := 2) (d := 3) (e := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩
