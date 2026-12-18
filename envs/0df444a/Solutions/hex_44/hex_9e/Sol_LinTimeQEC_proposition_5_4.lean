-- Prove2me | solution 1 for LinTimeQEC.proposition_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:45:52.778849+00:00
-- url     : https://prove2.me/submissions/eb4cb901-59c7-478a-b939-1a3b919f2b39

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

open LinTimeQEC

namespace C54

/-- size of a mux-tree block on `k` inputs -/
def bsz : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * bsz k + 3

lemma bsz_pos (k : ℕ) : 1 ≤ bsz k := by
  cases k <;> simp [bsz]

/-- gates of a block computing `f (L.map val)`, placed at absolute wire `off` -/
def block : (L : List ℕ) → (f : List Bool → Bool) → (off : ℕ) → List BGate
  | [], f, _ => [BGate.const (f [])]
  | a :: L, f, off =>
      block L (fun bs => f (true :: bs)) off ++
      block L (fun bs => f (false :: bs)) (off + bsz L.length) ++
      [BGate.op (fun x y => x && y) a (off + bsz L.length - 1),
       BGate.op (fun x y => !x && y) a (off + 2 * bsz L.length - 1),
       BGate.op (fun x y => x || y) (off + 2 * bsz L.length) (off + 2 * bsz L.length + 1)]

lemma block_length (L : List ℕ) (f : List Bool → Bool) (off : ℕ) :
    (block L f off).length = bsz L.length := by
  induction L generalizing f off with
  | nil => simp [block, bsz]
  | cons a L ih => simp [block, bsz, ih]; ring

def run (pre : List Bool) (gs : List BGate) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.val vals]) pre

lemma run_append (pre : List Bool) (g1 g2 : List BGate) :
    run pre (g1 ++ g2) = run (run pre g1) g2 := by
  simp [run, List.foldl_append]

lemma run_cons (pre : List Bool) (g : BGate) (gs : List BGate) :
    run pre (g :: gs) = run (pre ++ [g.val pre]) gs := by
  simp [run]

lemma run_nil (pre : List Bool) : run pre [] = pre := rfl

lemma run_eq (pre : List Bool) (gs : List BGate) : ∃ t, run pre gs = pre ++ t := by
  induction gs generalizing pre with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (pre ++ [g.val pre])
    exact ⟨[g.val pre] ++ t, by rw [run_cons, ht]; simp⟩

lemma run_length (pre : List Bool) (gs : List BGate) :
    (run pre gs).length = pre.length + gs.length := by
  induction gs generalizing pre with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp; ring

lemma run_prefix (pre : List Bool) (gs : List BGate) (w : ℕ) (hw : w < pre.length) :
    (run pre gs).getD w false = pre.getD w false := by
  obtain ⟨t, ht⟩ := run_eq pre gs
  rw [ht, List.getD_append _ _ _ _ hw]

lemma block_val (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (pre : List Bool)
    (hpre : pre.length = off) (hL : ∀ w ∈ L, w < off) :
    (run pre (block L f off)).getD (off + bsz L.length - 1) false =
      f (L.map fun w => pre.getD w false) := by
  induction L generalizing f off pre with
  | nil =>
    show (run pre [BGate.const (f [])]).getD (off + 1 - 1) false = f []
    simp only [run, List.foldl_cons, List.foldl_nil, BGate.val]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hpre]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    set S := bsz L.length with hS
    have hS1 : 1 ≤ S := bsz_pos _
    set f1 : List Bool → Bool := fun bs => f (true :: bs) with hf1
    set f0 : List Bool → Bool := fun bs => f (false :: bs) with hf0
    set v1 := run pre (block L f1 off) with hv1
    set v2 := run v1 (block L f0 (off + S)) with hv2
    have hv1len : v1.length = off + S := by rw [hv1, run_length, block_length, hpre]
    have hv2len : v2.length = off + S + S := by rw [hv2, run_length, block_length, hv1len]
    have e1 : v1.getD (off + S - 1) false = f1 (L.map fun w => pre.getD w false) :=
      ih f1 off pre hpre hL'
    have e0' : v2.getD (off + S + S - 1) false = f0 (L.map fun w => v1.getD w false) :=
      ih f0 (off + S) v1 hv1len (fun w hw => by have := hL' w hw; omega)
    have hmap : (L.map fun w => v1.getD w false) = (L.map fun w => pre.getD w false) := by
      apply List.map_congr_left
      intro w hw
      exact run_prefix pre _ w (by rw [hpre]; exact hL' w hw)
    rw [hmap] at e0'
    have e1' : v2.getD (off + S - 1) false = f1 (L.map fun w => pre.getD w false) := by
      rw [hv2, run_prefix v1 _ _ (by omega)]; exact e1
    have eav1 : v1.getD a false = pre.getD a false := run_prefix pre _ a (by omega)
    have eav2 : v2.getD a false = pre.getD a false := by
      rw [hv2, run_prefix v1 _ _ (by omega)]; exact eav1
    have hblk : block (a :: L) f off = block L f1 off ++ block L f0 (off + S) ++
        [BGate.op (fun x y => x && y) a (off + S - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * S - 1),
         BGate.op (fun x y => x || y) (off + 2 * S) (off + 2 * S + 1)] := rfl
    rw [hblk, run_append, run_append, ← hv1, ← hv2]
    simp only [run, List.foldl_cons, List.foldl_nil, BGate.val]
    have hlen : (List.length (a :: L)) = L.length + 1 := rfl
    rw [hlen]
    simp only [bsz]
    rw [← hS]
    have i1 : off + (2 * S + 3) - 1 = v2.length + 2 := by omega
    rw [i1]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [List.length_append, List.length_singleton]
    have i2 : v2.length + 2 - (v2.length + 1 + 1) = 0 := by omega
    rw [i2]
    simp only [List.getD_cons_zero]
    have g1 : (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false] ++
        [!(v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD a false &&
          (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD (off + 2 * S - 1) false]).getD
          (off + 2 * S) false = (v2.getD a false && v2.getD (off + S - 1) false) := by
      rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have : off + 2 * S - v2.length = 0 := by omega
      rw [this]; simp
    have g2 : (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false] ++
        [!(v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD a false &&
          (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD (off + 2 * S - 1) false]).getD
          (off + 2 * S + 1) false =
        (!(v2.getD a false) && v2.getD (off + 2 * S - 1) false) := by
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
      have : off + 2 * S + 1 - (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).length = 0 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [this]
      simp only [List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    rw [g1, g2]
    have i3 : off + 2 * S - 1 = off + S + S - 1 := by omega
    rw [i3, e0', e1', eav2]
    simp only [List.map_cons, hf1, hf0]
    cases pre.getD a false <;> simp

def drun (pre : List ℕ) (gs : List BGate) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) pre

lemma drun_append (pre : List ℕ) (g1 g2 : List BGate) :
    drun pre (g1 ++ g2) = drun (drun pre g1) g2 := by
  simp [drun, List.foldl_append]

lemma drun_cons (pre : List ℕ) (g : BGate) (gs : List BGate) :
    drun pre (g :: gs) = drun (pre ++ [g.depth pre]) gs := by
  simp [drun]

lemma drun_eq (pre : List ℕ) (gs : List BGate) : ∃ t, drun pre gs = pre ++ t := by
  induction gs generalizing pre with
  | nil => exact ⟨[], by simp [drun]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (pre ++ [g.depth pre])
    exact ⟨[g.depth pre] ++ t, by rw [drun_cons, ht]; simp⟩

lemma drun_length (pre : List ℕ) (gs : List BGate) :
    (drun pre gs).length = pre.length + gs.length := by
  induction gs generalizing pre with
  | nil => simp [drun]
  | cons g gs ih => rw [drun_cons, ih]; simp; ring

lemma drun_prefix (pre : List ℕ) (gs : List BGate) (w : ℕ) (hw : w < pre.length) :
    (drun pre gs).getD w 0 = pre.getD w 0 := by
  obtain ⟨t, ht⟩ := drun_eq pre gs
  rw [ht, List.getD_append _ _ _ _ hw]

lemma block_depth (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (pre : List ℕ) (d0 : ℕ)
    (hpre : pre.length = off) (hL : ∀ w ∈ L, w < off) (hd : ∀ w ∈ L, pre.getD w 0 ≤ d0) :
    (drun pre (block L f off)).getD (off + bsz L.length - 1) 0 ≤ d0 + 2 * L.length := by
  induction L generalizing f off pre with
  | nil =>
    show (drun pre [BGate.const (f [])]).getD (off + 1 - 1) 0 ≤ d0 + 2 * 0
    simp only [drun, List.foldl_cons, List.foldl_nil, BGate.depth]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hpre]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hda : pre.getD a 0 ≤ d0 := hd a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    have hd' : ∀ w ∈ L, pre.getD w 0 ≤ d0 := fun w hw => hd w (by simp [hw])
    set S := bsz L.length with hS
    have hS1 : 1 ≤ S := bsz_pos _
    set f1 : List Bool → Bool := fun bs => f (true :: bs) with hf1
    set f0 : List Bool → Bool := fun bs => f (false :: bs) with hf0
    set v1 := drun pre (block L f1 off) with hv1
    set v2 := drun v1 (block L f0 (off + S)) with hv2
    have hv1len : v1.length = off + S := by rw [hv1, drun_length, block_length, hpre]
    have hv2len : v2.length = off + S + S := by rw [hv2, drun_length, block_length, hv1len]
    have e1 : v1.getD (off + S - 1) 0 ≤ d0 + 2 * L.length := ih f1 off pre hpre hL' hd'
    have e0 : v2.getD (off + S + S - 1) 0 ≤ d0 + 2 * L.length := by
      apply ih f0 (off + S) v1 hv1len (fun w hw => by have := hL' w hw; omega)
      intro w hw
      rw [hv1, drun_prefix pre _ w (by rw [hpre]; exact hL' w hw)]
      exact hd' w hw
    have e1' : v2.getD (off + S - 1) 0 ≤ d0 + 2 * L.length := by
      rw [hv2, drun_prefix v1 _ _ (by omega)]; exact e1
    have eav2 : v2.getD a 0 ≤ d0 := by
      rw [hv2, drun_prefix v1 _ _ (by omega), hv1, drun_prefix pre _ _ (by omega)]; exact hda
    have hblk : block (a :: L) f off = block L f1 off ++ block L f0 (off + S) ++
        [BGate.op (fun x y => x && y) a (off + S - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * S - 1),
         BGate.op (fun x y => x || y) (off + 2 * S) (off + 2 * S + 1)] := rfl
    rw [hblk, drun_append, drun_append, ← hv1, ← hv2]
    simp only [drun, List.foldl_cons, List.foldl_nil, BGate.depth]
    have hlen : (List.length (a :: L)) = L.length + 1 := rfl
    rw [hlen]
    simp only [bsz]
    rw [← hS]
    have i1 : off + (2 * S + 3) - 1 = v2.length + 2 := by omega
    rw [i1]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [List.length_append, List.length_singleton]
    have i2 : v2.length + 2 - (v2.length + 1 + 1) = 0 := by omega
    rw [i2]
    simp only [List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    have i4 : off + 2 * S - v2.length = 0 := by omega
    have i5 : off + 2 * S + 1 - (v2.length + 1) = 0 := by omega
    simp only [List.length_append, List.length_singleton, i4, i5, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    have i3 : off + 2 * S - 1 = off + S + S - 1 := by omega
    rw [i3]
    have := e0
    have := e1'
    have := eav2
    simp only [Nat.max_def]
    split_ifs <;> omega

/-- All gates read only earlier wires. -/
def AllWF (gs : List BGate) (off : ℕ) : Prop := ∀ (k : ℕ) (hk : k < gs.length), (gs[k]).WF (off + k)

lemma AllWF_append (g1 g2 : List BGate) (off : ℕ) (h1 : AllWF g1 off) (h2 : AllWF g2 (off + g1.length)) :
    AllWF (g1 ++ g2) off := by
  intro k hk
  by_cases hk1 : k < g1.length
  · rw [List.getElem_append_left hk1]; exact h1 k hk1
  · push_neg at hk1
    rw [List.getElem_append_right hk1]
    have hk2 : k - g1.length < g2.length := by simp at hk; omega
    have := h2 (k - g1.length) hk2
    have e : off + g1.length + (k - g1.length) = off + k := by omega
    rw [e] at this; exact this

lemma block_wf (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (hL : ∀ w ∈ L, w < off) :
    AllWF (block L f off) off := by
  induction L generalizing f off with
  | nil =>
    intro k hk
    simp [block] at hk
    subst hk
    simp [block, BGate.WF]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    have hS1 : 1 ≤ bsz L.length := bsz_pos _
    show AllWF (block L (fun bs => f (true :: bs)) off ++ block L (fun bs => f (false :: bs)) (off + bsz L.length) ++
        [BGate.op (fun x y => x && y) a (off + bsz L.length - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * bsz L.length - 1),
         BGate.op (fun x y => x || y) (off + 2 * bsz L.length) (off + 2 * bsz L.length + 1)]) off
    apply AllWF_append
    · apply AllWF_append
      · exact ih _ off hL'
      · rw [block_length]
        exact ih _ (off + bsz L.length) (fun w hw => by have := hL' w hw; omega)
    · simp only [List.length_append, block_length]
      intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [BGate.WF] <;> omega


abbrev Task := List ℕ × (List Bool → Bool)

def blocks : List Task → ℕ → List BGate
  | [], _ => []
  | t :: ts, off => block t.1 t.2 off ++ blocks ts (off + bsz t.1.length)

def bouts : List Task → ℕ → List ℕ
  | [], _ => []
  | t :: ts, off => (off + bsz t.1.length - 1) :: bouts ts (off + bsz t.1.length)

lemma bouts_length (ts : List Task) (off : ℕ) : (bouts ts off).length = ts.length := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih => simp [bouts, ih]

lemma blocks_length (ts : List Task) (off : ℕ) :
    (blocks ts off).length = (ts.map fun t => bsz t.1.length).sum := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih => simp [blocks, ih, block_length]

lemma bouts_lt (ts : List Task) (off : ℕ) :
    ∀ o ∈ bouts ts off, o < off + (blocks ts off).length := by
  induction ts generalizing off with
  | nil => simp [bouts]
  | cons t ts ih =>
    intro o ho
    simp only [bouts, List.mem_cons] at ho
    have h1 := bsz_pos t.1.length
    simp only [blocks, List.length_append, block_length]
    rcases ho with rfl | ho
    · omega
    · have := ih _ o ho; omega

lemma blocks_val (ts : List Task) (off : ℕ) (pre : List Bool) (hpre : pre.length = off)
    (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) :
    ∀ k < ts.length, (run pre (blocks ts off)).getD ((bouts ts off).getD k 0) false =
      (ts.getD k ([], fun _ => false)).2 ((ts.getD k ([], fun _ => false)).1.map fun w => pre.getD w false) := by
  induction ts generalizing off pre with
  | nil => intro k hk; simp at hk
  | cons t ts ih =>
    intro k hk
    have ht : ∀ w ∈ t.1, w < off := hL t (by simp)
    have hts : ∀ t' ∈ ts, ∀ w ∈ t'.1, w < off := fun t' h' => hL t' (by simp [h'])
    have h1 := bsz_pos t.1.length
    set v1 := run pre (block t.1 t.2 off) with hv1
    have hv1len : v1.length = off + bsz t.1.length := by rw [hv1, run_length, block_length, hpre]
    simp only [blocks, bouts, run_append]
    rw [← hv1]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [run_prefix v1 _ _ (by omega)]
      exact block_val t.1 t.2 off pre hpre ht
    | succ k =>
      simp only [List.getD_cons_succ]
      have hk' : k < ts.length := by simp at hk; omega
      rw [ih (off + bsz t.1.length) v1 hv1len (fun t' h' w hw => by have := hts t' h' w hw; omega) k hk']
      have hmem : ts.getD k ([], fun _ => false) ∈ ts := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      have hm : List.map (fun w => v1.getD w false) (ts.getD k ([], fun _ => false)).1 =
          List.map (fun w => pre.getD w false) (ts.getD k ([], fun _ => false)).1 :=
        List.map_congr_left (fun w hw => run_prefix pre _ w (by rw [hpre]; exact hts _ hmem w hw))
      rw [hm]

lemma blocks_depth (ts : List Task) (off : ℕ) (pre : List ℕ) (d0 K : ℕ) (hpre : pre.length = off)
    (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) (hd : ∀ t ∈ ts, ∀ w ∈ t.1, pre.getD w 0 ≤ d0)
    (hK : ∀ t ∈ ts, t.1.length ≤ K) :
    ∀ k < ts.length, (drun pre (blocks ts off)).getD ((bouts ts off).getD k 0) 0 ≤ d0 + 2 * K := by
  induction ts generalizing off pre with
  | nil => intro k hk; simp at hk
  | cons t ts ih =>
    intro k hk
    have ht : ∀ w ∈ t.1, w < off := hL t (by simp)
    have hts : ∀ t' ∈ ts, ∀ w ∈ t'.1, w < off := fun t' h' => hL t' (by simp [h'])
    have h1 := bsz_pos t.1.length
    set v1 := drun pre (block t.1 t.2 off) with hv1
    have hv1len : v1.length = off + bsz t.1.length := by rw [hv1, drun_length, block_length, hpre]
    simp only [blocks, bouts, drun_append]
    rw [← hv1]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [drun_prefix v1 _ _ (by omega)]
      have hb := block_depth t.1 t.2 off pre d0 hpre ht (hd t (by simp))
      rw [← hv1] at hb
      have := hK t (by simp)
      omega
    | succ k =>
      simp only [List.getD_cons_succ]
      have hk' : k < ts.length := by simp at hk; omega
      apply ih (off + bsz t.1.length) v1 hv1len (fun t' h' w hw => by have := hts t' h' w hw; omega)
        _ (fun t' h' => hK t' (by simp [h'])) k hk'
      intro t' h' w hw
      rw [hv1, drun_prefix pre _ w (by rw [hpre]; exact hts t' h' w hw)]
      exact hd t' (by simp [h']) w hw

lemma blocks_wf (ts : List Task) (off : ℕ) (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) :
    AllWF (blocks ts off) off := by
  induction ts generalizing off with
  | nil => intro k hk; simp [blocks] at hk
  | cons t ts ih =>
    simp only [blocks]
    apply AllWF_append
    · exact block_wf t.1 t.2 off (hL t (by simp))
    · rw [block_length]
      apply ih
      intro t' h' w hw
      have := hL t' (by simp [h']) w hw
      omega


variable {n m : ℕ}

instance decQ1 (G : ZGraph n m) (w : Fin m → ZMod 2) (j : Fin n) : Decidable (G.qualR1 w j) := by
  unfold ZGraph.qualR1; infer_instance

instance decQ2 (G : ZGraph n m) (w : Fin m → ZMod 2) (r : Fin m) : Decidable (G.qualR2 w r) := by
  unfold ZGraph.qualR2; infer_instance

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

def thr (bs : List Bool) : Bool := decide (bs.count false < bs.count true)
def xr (bs : List Bool) : Bool := decide (bs.count true % 2 = 1)

lemma card_len (Q : Fin m → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card = ((List.finRange m).filter (fun x => decide (Q x))).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp


def toZ (b : Bool) : ZMod 2 := if b then 1 else 0
def xz (bs : List Bool) : Bool := decide ((bs.map toZ).sum = 1)

lemma toZ_dec (x : ZMod 2) : toZ (decide (x = 1)) = x := by
  rcases zmod2_cases x with h | h <;> simp [h, toZ]

lemma sum_ite_list (P : Fin m → Prop) [DecidablePred P] (g : Fin m → ZMod 2) :
    ∑ x : Fin m, (if P x then g x else 0) =
      (((List.finRange m).filter (fun x => decide (P x))).map g).sum := by
  rw [← Finset.sum_filter]
  rw [← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
  congr 1
  ext x; simp

lemma sum_ite_list' (P : Fin n → Prop) [DecidablePred P] (g : Fin n → ZMod 2) :
    ∑ x : Fin n, (if P x then g x else 0) =
      (((List.finRange n).filter (fun x => decide (P x))).map g).sum := by
  rw [← Finset.sum_filter]
  rw [← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1
  ext x; simp

lemma sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (g : β → ZMod 2) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma sum_flatMap' {α : Type} (l : List α) (f : α → List (ZMod 2)) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

instance decL1 (G : ZGraph n m) (w : Fin m → ZMod 2) (i : Fin n) : Decidable (G.qualL1 w i) := by
  unfold ZGraph.qualL1; infer_instance

instance decL2 (G : ZGraph n m) (w : Fin m → ZMod 2) (ℓ : Fin m) : Decidable (G.qualL2 w ℓ) := by
  unfold ZGraph.qualL2; infer_instance

/-- layer 1 -/
def Dl (G : ZGraph n m) (ℓ : Fin m) : List ℕ :=
  ((List.finRange m).filter (fun r => G.d ℓ r)).map Fin.val
def T1 (G : ZGraph n m) : List Task := (List.finRange m).map (fun ℓ => (Dl G ℓ, thr))
def off2 (G : ZGraph n m) : ℕ := m + (blocks (T1 G) m).length
def Zw (G : ZGraph n m) (ℓ : Fin m) : ℕ := (bouts (T1 G) m).getD ℓ.val 0
/-- layer 2 -/
def Hr (G : ZGraph n m) (r : Fin m) : List ℕ :=
  [r.val] ++ ((List.finRange n).filter (fun j => G.a j r)).flatMap
      (fun j => ((List.finRange m).filter (fun ℓ => G.b j ℓ)).map (Zw G)) ++
    ((List.finRange m).filter (fun ℓ => G.d ℓ r)).map (Zw G)
def T2 (G : ZGraph n m) : List Task := (List.finRange m).map (fun r => (Hr G r, xz))
def off3 (G : ZGraph n m) : ℕ := off2 G + (blocks (T2 G) (off2 G)).length
def Sw (G : ZGraph n m) (r : Fin m) : ℕ := (bouts (T2 G) (off2 G)).getD r.val 0
/-- layer 3 -/
def T3 (G : ZGraph n m) : List Task :=
  (List.finRange n).map (fun i => (((List.finRange m).filter (fun r => G.a i r)).map (Sw G), thr))
def off4 (G : ZGraph n m) : ℕ := off3 G + (blocks (T3 G) (off3 G)).length
def Qw (G : ZGraph n m) (i : Fin n) : ℕ := (bouts (T3 G) (off3 G)).getD i.val 0
/-- layer 4 -/
def T4 (G : ZGraph n m) : List Task :=
  (List.finRange n).map (fun i => (((List.finRange m).filter (fun ℓ => G.b i ℓ)).map (Zw G) ++ [Qw G i], xz))
def gts (G : ZGraph n m) : List BGate :=
  blocks (T1 G) m ++ blocks (T2 G) (off2 G) ++ blocks (T3 G) (off3 G) ++ blocks (T4 G) (off4 G)
def ots (G : ZGraph n m) : List ℕ := bouts (T4 G) (off4 G)

lemma bmem_lt (ts : List Task) (off k : ℕ) (hk : k < ts.length) :
    (bouts ts off).getD k 0 < off + (blocks ts off).length := by
  have hl : k < (bouts ts off).length := by rw [bouts_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  exact bouts_lt ts off _ (List.getElem_mem _)

lemma Zw_lt (G : ZGraph n m) (ℓ : Fin m) : Zw G ℓ < off2 G :=
  bmem_lt (T1 G) m ℓ.val (by simp [T1])
lemma Sw_lt (G : ZGraph n m) (r : Fin m) : Sw G r < off3 G :=
  bmem_lt (T2 G) (off2 G) r.val (by simp [T2])
lemma Qw_lt (G : ZGraph n m) (i : Fin n) : Qw G i < off4 G :=
  bmem_lt (T3 G) (off3 G) i.val (by simp [T3])
lemma m_le_off2 (G : ZGraph n m) : m ≤ off2 G := by unfold off2; omega
lemma off2_le_off3 (G : ZGraph n m) : off2 G ≤ off3 G := by unfold off3; omega
lemma off3_le_off4 (G : ZGraph n m) : off3 G ≤ off4 G := by unfold off4; omega

lemma T1_refs (G : ZGraph n m) : ∀ t ∈ T1 G, ∀ w ∈ t.1, w < m := by
  intro t ht w hw
  simp only [T1, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨ℓ, rfl⟩ := ht
  simp only [Dl, List.mem_map] at hw
  obtain ⟨r, _, rfl⟩ := hw; exact r.isLt

lemma T2_refs (G : ZGraph n m) : ∀ t ∈ T2 G, ∀ w ∈ t.1, w < off2 G := by
  intro t ht w hw
  simp only [T2, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨r, rfl⟩ := ht
  simp only [Hr, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map] at hw
  have h1 := m_le_off2 G
  rcases hw with (rfl | ⟨j, _, ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩
  · have := r.isLt; omega
  · exact Zw_lt G ℓ
  · exact Zw_lt G ℓ

lemma T3_refs (G : ZGraph n m) : ∀ t ∈ T3 G, ∀ w ∈ t.1, w < off3 G := by
  intro t ht w hw
  simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨i, rfl⟩ := ht
  simp only [List.mem_map] at hw
  obtain ⟨r, _, rfl⟩ := hw
  exact Sw_lt G r

lemma T4_refs (G : ZGraph n m) : ∀ t ∈ T4 G, ∀ w ∈ t.1, w < off4 G := by
  intro t ht w hw
  simp only [T4, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨i, rfl⟩ := ht
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw
  have h2 := off2_le_off3 G
  have h3 := off3_le_off4 G
  rcases hw with ⟨ℓ, _, rfl⟩ | rfl
  · have := Zw_lt G ℓ; omega
  · exact Qw_lt G i

def circ (G : ZGraph n m) : BoolCircuit where
  nIn := m
  gates := gts G
  outs := ots G
  wf := by
    have h1 := blocks_wf (T1 G) m (T1_refs G)
    have h2 := blocks_wf (T2 G) (off2 G) (T2_refs G)
    have h3 := blocks_wf (T3 G) (off3 G) (T3_refs G)
    have h4 := blocks_wf (T4 G) (off4 G) (T4_refs G)
    have a12 := AllWF_append _ _ m h1 h2
    have a123 := AllWF_append _ _ m a12 (by
      simp only [List.length_append]
      have : m + ((blocks (T1 G) m).length + (blocks (T2 G) (off2 G)).length) = off3 G := by
        simp only [off3, off2]; ring
      rw [this]; exact h3)
    have a1234 := AllWF_append _ _ m a123 (by
      simp only [List.length_append]
      have : m + ((blocks (T1 G) m).length + (blocks (T2 G) (off2 G)).length +
          (blocks (T3 G) (off3 G)).length) = off4 G := by
        simp only [off4, off3, off2]; ring
      rw [this]; exact h4)
    exact a1234
  outs_lt := by
    intro o ho
    have := bouts_lt (T4 G) (off4 G) o ho
    simp only [gts, List.length_append, off4, off3, off2] at this ⊢
    omega


lemma count_map_true {α : Type} (l : List α) (p : α → Bool) :
    (l.map p).count true = (l.filter p).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x _
  simp

lemma count_map_false {α : Type} (l : List α) (p : α → Bool) :
    (l.map p).count false = (l.filter (fun x => !p x)).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x _
  cases h : p x <;> simp [h]

lemma init_getD (σz : Fin m → ZMod 2) (ℓ : Fin m) :
    (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD ℓ.val false = decide (σz ℓ = 1) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [toBits]

lemma thr_dl (G : ZGraph n m) (σx : Fin m → ZMod 2) (ℓ : Fin m) :
    thr ((Dl G ℓ).map fun w => (List.ofFn fun i : Fin m => (toBits σx).getD i false).getD w false) =
      decide (G.qualL2 σx ℓ) := by
  have e : ((Dl G ℓ).map fun w => (List.ofFn fun i : Fin m => (toBits σx).getD i false).getD w false) =
      ((List.finRange m).filter (fun r => G.d ℓ r)).map (fun r => decide (σx r = 1)) := by
    simp only [Dl, List.map_map]
    apply List.map_congr_left
    intro r _
    exact init_getD σx r
  rw [e]
  unfold thr
  rw [decide_eq_decide]
  unfold ZGraph.qualL2
  rw [count_map_true, count_map_false, List.filter_filter, List.filter_filter, card_len, card_len]
  have e1 : (List.filter (fun a => !decide (σx a = 1) && G.d ℓ a) (List.finRange m)) =
      (List.filter (fun x => decide (G.d ℓ x = true ∧ σx x = 0)) (List.finRange m)) := by
    apply List.filter_congr; intro r _
    rcases zmod2_cases (σx r) with h | h <;> simp [h, Bool.and_comm]
  have e2 : (List.filter (fun a => decide (σx a = 1) && G.d ℓ a) (List.finRange m)) =
      (List.filter (fun x => decide (G.d ℓ x = true ∧ σx x = 1)) (List.finRange m)) := by
    apply List.filter_congr; intro r _
    rcases zmod2_cases (σx r) with h | h <;> simp [h, Bool.and_comm]
  rw [e1, e2]

lemma thr_a (G : ZGraph n m) (w : Fin m → ZMod 2) (i : Fin n) :
    thr (((List.finRange m).filter (fun r => G.a i r)).map (fun r => decide (w r = 1))) =
      decide (G.qualL1 w i) := by
  unfold thr
  rw [decide_eq_decide]
  unfold ZGraph.qualL1
  rw [count_map_true, count_map_false, List.filter_filter, List.filter_filter, card_len, card_len]
  have e1 : (List.filter (fun a => !decide (w a = 1) && G.a i a) (List.finRange m)) =
      (List.filter (fun x => decide (G.a i x = true ∧ w x = 0)) (List.finRange m)) := by
    apply List.filter_congr; intro r _
    rcases zmod2_cases (w r) with h | h <;> simp [h, Bool.and_comm]
  have e2 : (List.filter (fun a => decide (w a = 1) && G.a i a) (List.finRange m)) =
      (List.filter (fun x => decide (G.a i x = true ∧ w x = 1)) (List.finRange m)) := by
    apply List.filter_congr; intro r _
    rcases zmod2_cases (w r) with h | h <;> simp [h, Bool.and_comm]
  rw [e1, e2]

lemma bit_mul (b : Bool) (x : ZMod 2) : bitOf b * x = if b = true then x else 0 := by
  cases b <;> simp [bitOf]

lemma Cmul (G : ZGraph n m) (zz : Fin m → ZMod 2) (r : Fin m) :
    (G.C.mulVec zz) r =
      (((List.finRange n).filter (fun j => G.a j r)).map
          (fun j => (((List.finRange m).filter (fun ℓ => G.b j ℓ)).map zz).sum)).sum +
        (((List.finRange m).filter (fun ℓ => G.d ℓ r)).map zz).sum := by
  have h1 : (G.C.mulVec zz) r = ∑ j : Fin n, bitOf (G.a j r) * (∑ ℓ : Fin m, bitOf (G.b j ℓ) * zz ℓ) +
      ∑ ℓ : Fin m, bitOf (G.d ℓ r) * zz ℓ := by
    simp only [Matrix.mulVec, dotProduct, ZGraph.C, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, ZGraph.A, ZGraph.B, ZGraph.D, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro ℓ _
    ring
  rw [h1]
  simp only [bit_mul]
  rw [sum_ite_list' (fun j => G.a j r = true), sum_ite_list (fun ℓ => G.d ℓ r = true)]
  congr 1
  · congr 1
    have hf : (List.finRange n).filter (fun x => decide (G.a x r = true)) =
        (List.finRange n).filter (fun j => G.a j r) := by
      apply List.filter_congr; intro x _; simp
    rw [hf]
    apply List.map_congr_left
    intro j _
    rw [sum_ite_list (fun ℓ => G.b j ℓ = true)]
    congr 2
    apply List.filter_congr; intro x _; simp
  · congr 2
    apply List.filter_congr; intro x _; simp


lemma toZ_decide (P : Prop) [Decidable P] : toZ (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h, toZ]

lemma getD_map_fin {α : Type} (l : List α) (k : ℕ) (hk : k < l.length) (d : α) :
    l.getD k d = l[k] := List.getD_eq_getElem _ _ hk

lemma alg4_eq (G : ZGraph n m) (σx : Fin m → ZMod 2) (i : Fin n) :
    G.alg4 σx i =
      (((List.finRange m).filter (fun ℓ => G.b i ℓ)).map
          (fun ℓ => if G.qualL2 σx ℓ then (1 : ZMod 2) else 0)).sum +
        (if G.qualL1 (σx + G.C.mulVec (fun ℓ => if G.qualL2 σx ℓ then (1 : ZMod 2) else 0)) i then 1 else 0) := by
  have hzz : (fun ℓ => @ite _ (G.qualL2 σx ℓ) (Classical.propDecidable _) (1 : ZMod 2) 0) =
      (fun ℓ => if G.qualL2 σx ℓ then (1 : ZMod 2) else 0) := by
    funext ℓ; by_cases h : G.qualL2 σx ℓ <;> simp [h]
  show (G.B.transpose.mulVec (fun ℓ => @ite _ (G.qualL2 σx ℓ) (Classical.propDecidable _) (1 : ZMod 2) 0)) i +
      @ite _ (G.qualL1 (σx + G.C.mulVec (fun ℓ => @ite _ (G.qualL2 σx ℓ) (Classical.propDecidable _) (1 : ZMod 2) 0)) i)
        (Classical.propDecidable _) 1 0 = _
  rw [hzz]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ZGraph.B, bit_mul]
    rw [sum_ite_list (fun ℓ => G.b i ℓ = true)]
    congr 2
    apply List.filter_congr; intro x _; simp
  · by_cases h : G.qualL1 (σx + G.C.mulVec (fun ℓ => if G.qualL2 σx ℓ then (1 : ZMod 2) else 0)) i <;> simp [h]

lemma circ_eval (G : ZGraph n m) (σx : Fin m → ZMod 2) :
    (circ G).eval (toBits σx) = toBits (G.alg4 σx) := by
  set init := (List.ofFn fun i : Fin m => (toBits σx).getD i false) with hinit
  have hinitlen : init.length = m := by simp [hinit]
  set v1 := run init (blocks (T1 G) m) with hv1
  have hv1len : v1.length = off2 G := by rw [hv1, run_length, hinitlen]; rfl
  set v2 := run v1 (blocks (T2 G) (off2 G)) with hv2
  have hv2len : v2.length = off3 G := by rw [hv2, run_length, hv1len]; rfl
  set v3 := run v2 (blocks (T3 G) (off3 G)) with hv3
  have hv3len : v3.length = off4 G := by rw [hv3, run_length, hv2len]; rfl
  have hval : (circ G).values (toBits σx) = run v3 (blocks (T4 G) (off4 G)) := by
    show run init (gts G) = _
    rw [gts, run_append, run_append, run_append]
  set zz : Fin m → ZMod 2 := fun ℓ => if G.qualL2 σx ℓ then 1 else 0 with hzz
  set σh := σx + G.C.mulVec zz with hσh
  have h2 := off2_le_off3 G
  have h3 := off3_le_off4 G
  have h1 := m_le_off2 G
  -- layer 1
  have hZ1 : ∀ ℓ : Fin m, v1.getD (Zw G ℓ) false = decide (G.qualL2 σx ℓ) := by
    intro ℓ
    have := blocks_val (T1 G) m init hinitlen (T1_refs G) ℓ.val (by simp [T1])
    have hT : (T1 G).getD ℓ.val ([], fun _ => false) = (Dl G ℓ, thr) := by
      rw [List.getD_eq_getElem _ _ (by simp [T1])]; simp [T1]
    rw [hT] at this
    simp only at this
    rw [Zw, ← hv1] at *
    rw [this, thr_dl]
  have hZ2 : ∀ ℓ : Fin m, v2.getD (Zw G ℓ) false = decide (G.qualL2 σx ℓ) := by
    intro ℓ; rw [hv2, run_prefix v1 _ _ (by have := Zw_lt G ℓ; omega)]; exact hZ1 ℓ
  have hZ3 : ∀ ℓ : Fin m, v3.getD (Zw G ℓ) false = decide (G.qualL2 σx ℓ) := by
    intro ℓ; rw [hv3, run_prefix v2 _ _ (by have := Zw_lt G ℓ; omega)]; exact hZ2 ℓ
  have hX : ∀ r : Fin m, v1.getD r.val false = decide (σx r = 1) := by
    intro r; rw [hv1, run_prefix init _ _ (by have := r.isLt; omega)]; exact init_getD σx r
  -- layer 2
  have hS2 : ∀ r : Fin m, v2.getD (Sw G r) false = decide (σh r = 1) := by
    intro r
    have := blocks_val (T2 G) (off2 G) v1 hv1len (T2_refs G) r.val (by simp [T2])
    have hT : (T2 G).getD r.val ([], fun _ => false) = (Hr G r, xz) := by
      rw [List.getD_eq_getElem _ _ (by simp [T2])]; simp [T2]
    rw [hT] at this
    simp only at this
    rw [Sw, ← hv2] at *
    rw [this]
    unfold xz
    rw [decide_eq_decide]
    have hsum : (((Hr G r).map fun w => v1.getD w false).map toZ).sum = σh r := by
      simp only [Hr, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, List.map_flatMap, List.map_map]
      rw [sum_flatMap']
      rw [hσh, Pi.add_apply, Cmul]
      have ex : (toZ ∘ fun w => v1.getD w false) r.val = σx r := by
        simp only [Function.comp]; rw [hX r, toZ_dec]
      have ez : ∀ ℓ : Fin m, ((toZ ∘ fun w => v1.getD w false) ∘ Zw G) ℓ = zz ℓ := by
        intro ℓ; simp only [Function.comp]; rw [hZ1 ℓ, toZ_decide]
      simp only [Function.comp] at ex ez ⊢
      rw [ex, add_assoc]
      congr 1
      congr 1
      · congr 1
        apply List.map_congr_left; intro j _
        congr 1
        apply List.map_congr_left; intro ℓ _
        exact ez ℓ
      · congr 1
        apply List.map_congr_left; intro ℓ _
        exact ez ℓ
    rw [hsum]
  have hS3 : ∀ r : Fin m, v3.getD (Sw G r) false = decide (σh r = 1) := by
    intro r; rw [hv3, run_prefix v2 _ _ (by have := Sw_lt G r; omega)]; exact hS2 r
  -- layer 3
  have hQ3 : ∀ i : Fin n, v3.getD (Qw G i) false = decide (G.qualL1 σh i) := by
    intro i
    have := blocks_val (T3 G) (off3 G) v2 hv2len (T3_refs G) i.val (by simp [T3])
    have hT : (T3 G).getD i.val ([], fun _ => false) =
        (((List.finRange m).filter (fun r => G.a i r)).map (Sw G), thr) := by
      rw [List.getD_eq_getElem _ _ (by simp [T3])]; simp [T3]
    rw [hT] at this
    simp only at this
    rw [Qw, ← hv3] at *
    rw [this, List.map_map]
    have hm : List.map ((fun w => v2.getD w false) ∘ Sw G) ((List.finRange m).filter (fun r => G.a i r)) =
        ((List.finRange m).filter (fun r => G.a i r)).map (fun r => decide (σh r = 1)) := by
      apply List.map_congr_left; intro r _; exact hS2 r
    rw [hm, thr_a]
  -- outputs
  unfold BoolCircuit.eval
  rw [hval]
  apply List.ext_getElem
  · simp [circ, ots, bouts_length, T4, toBits]
  · intro k hk1 hk2
    have hk : k < n := by simpa [circ, ots, bouts_length, T4] using hk1
    rw [List.getElem_map]
    have ho : (circ G).outs[k]'(by simpa using hk1) = (bouts (T4 G) (off4 G)).getD k 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [bouts_length]; simp [T4]; exact hk)]
      rfl
    rw [ho]
    have hb := blocks_val (T4 G) (off4 G) v3 hv3len (T4_refs G) k (by simp [T4]; exact hk)
    have hT : (T4 G).getD k ([], fun _ => false) =
        (((List.finRange m).filter (fun ℓ => G.b ⟨k, hk⟩ ℓ)).map (Zw G) ++ [Qw G ⟨k, hk⟩], xz) := by
      rw [List.getD_eq_getElem _ _ (by simp [T4]; exact hk)]; simp [T4]
    rw [hT] at hb
    simp only at hb
    rw [hb]
    simp only [toBits, List.getElem_ofFn]
    unfold xz
    rw [decide_eq_decide, alg4_eq]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    have e1 : List.map (toZ ∘ (fun w => v3.getD w false) ∘ Zw G)
        ((List.finRange m).filter (fun ℓ => G.b ⟨k, hk⟩ ℓ)) =
        List.map (fun ℓ => if G.qualL2 σx ℓ then (1 : ZMod 2) else 0)
          ((List.finRange m).filter (fun ℓ => G.b ⟨k, hk⟩ ℓ)) := by
      apply List.map_congr_left; intro ℓ _
      simp only [Function.comp]; rw [hZ3 ℓ, toZ_decide]
    rw [e1, hQ3 ⟨k, hk⟩, toZ_decide]


lemma len_filter_eq (Q : Fin m → Bool) :
    ((List.finRange m).filter Q).length = (Finset.univ.filter fun x => Q x = true).card := by
  rw [card_len]
  congr 1
  apply List.filter_congr
  intro x _
  simp

lemma len_filter_eq' (Q : Fin n → Bool) :
    ((List.finRange n).filter Q).length = (Finset.univ.filter fun x => Q x = true).card := by
  rw [card_len]
  congr 1
  apply List.filter_congr
  intro x _
  simp

lemma bsz_mono : Monotone bsz := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [bsz]; omega

lemma foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

noncomputable def K2 (Δ1 Δ2 : ℕ) (ρ : ℝ) : ℕ := 1 + ⌈ρ * Δ1⌉₊ * Δ1 + Δ2

lemma len_Hr (G : ZGraph n m) (Δ1 Δ2 : ℕ) (ρ : ℝ) (hnm : (n : ℝ) = ρ * m)
    (hdeg : G.HasDegrees Δ1 Δ2) (r : Fin m) : (Hr G r).length ≤ K2 Δ1 Δ2 ρ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos r
  simp only [Hr, List.length_append, List.length_singleton, List.length_flatMap, List.length_map]
  rw [len_filter_eq (fun ℓ => G.d ℓ r), hdeg.2.2.2.2.2 r]
  have hs : (List.map (fun j => ((List.finRange m).filter (fun ℓ => G.b j ℓ)).length)
      ((List.finRange n).filter (fun j => G.a j r))) =
      List.replicate ((List.finRange n).filter (fun j => G.a j r)).length Δ1 := by
    apply List.eq_replicate_iff.2
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rw [len_filter_eq (fun ℓ => G.b j ℓ), hdeg.2.2.1 j]
  rw [hs, List.sum_replicate, smul_eq_mul, len_filter_eq' (fun j => G.a j r)]
  have hc : ((Finset.univ.filter fun j => G.a j r = true).card : ℝ) = ρ * Δ1 := by
    rw [hdeg.2.1 r, hnm]; field_simp
  have hc' : (Finset.univ.filter fun j => G.a j r = true).card ≤ ⌈ρ * Δ1⌉₊ := by
    have h1 := Nat.le_ceil (ρ * Δ1)
    have h2 : ((Finset.univ.filter fun j => G.a j r = true).card : ℝ) ≤ (⌈ρ * Δ1⌉₊ : ℝ) := by
      rw [hc]; exact h1
    exact_mod_cast h2
  unfold K2
  have := Nat.mul_le_mul_right Δ1 hc'
  omega


lemma circ_depth (G : ZGraph n m) (Δ1 Δ2 : ℕ) (ρ : ℝ) (hnm : (n : ℝ) = ρ * m)
    (hdeg : G.HasDegrees Δ1 Δ2) :
    (circ G).depth ≤ 2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 + 2 * (Δ1 + 1) := by
  set dinit := List.replicate m 0 with hdinit
  have hdinitlen : dinit.length = m := by simp [hdinit]
  set dw1 := drun dinit (blocks (T1 G) m) with hdw1
  have hdw1len : dw1.length = off2 G := by rw [hdw1, drun_length, hdinitlen]; rfl
  set dw2 := drun dw1 (blocks (T2 G) (off2 G)) with hdw2
  have hdw2len : dw2.length = off3 G := by rw [hdw2, drun_length, hdw1len]; rfl
  set dw3 := drun dw2 (blocks (T3 G) (off3 G)) with hdw3
  have hdw3len : dw3.length = off4 G := by rw [hdw3, drun_length, hdw2len]; rfl
  have h1 := m_le_off2 G
  have h2 := off2_le_off3 G
  have h3 := off3_le_off4 G
  have hin : ∀ w, w < m → dinit.getD w 0 = 0 := by
    intro w hw
    simp [hdinit, List.getD_eq_getElem?_getD, List.getElem?_replicate, hw]
  -- layer 1
  have hD1 : ∀ ℓ : Fin m, dw1.getD (Zw G ℓ) 0 ≤ 2 * Δ2 := by
    intro ℓ
    have := blocks_depth (T1 G) m dinit 0 Δ2 hdinitlen (T1_refs G)
      (fun t ht w hw => by rw [hin w (T1_refs G t ht w hw)])
      (fun t ht => by
        simp only [T1, List.mem_map, List.mem_finRange, true_and] at ht
        obtain ⟨ℓ', rfl⟩ := ht
        simp only [Dl, List.length_map]
        rw [len_filter_eq (fun r => G.d ℓ' r), hdeg.2.2.2.2.1 ℓ'])
      ℓ.val (by simp [T1])
    rw [← hdw1] at this
    simpa [Zw] using this
  have hD1in : ∀ r : Fin m, dw1.getD r.val 0 = 0 := by
    intro r; rw [hdw1, drun_prefix dinit _ _ (by have := r.isLt; omega)]; exact hin r.val r.isLt
  -- layer 2
  have hD2 : ∀ r : Fin m, dw2.getD (Sw G r) 0 ≤ 2 * Δ2 + 2 * K2 Δ1 Δ2 ρ := by
    intro r
    have := blocks_depth (T2 G) (off2 G) dw1 (2 * Δ2) (K2 Δ1 Δ2 ρ) hdw1len (T2_refs G)
      (fun t ht w hw => by
        simp only [T2, List.mem_map, List.mem_finRange, true_and] at ht
        obtain ⟨r', rfl⟩ := ht
        simp only [Hr, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map] at hw
        rcases hw with (rfl | ⟨j, _, ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩
        · rw [hD1in r']; omega
        · exact hD1 ℓ
        · exact hD1 ℓ)
      (fun t ht => by
        simp only [T2, List.mem_map, List.mem_finRange, true_and] at ht
        obtain ⟨r', rfl⟩ := ht
        exact len_Hr G Δ1 Δ2 ρ hnm hdeg r')
      r.val (by simp [T2])
    rw [← hdw2] at this
    simpa [Sw] using this
  -- layer 3
  have hD3 : ∀ i : Fin n, dw3.getD (Qw G i) 0 ≤ 2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 := by
    intro i
    have := blocks_depth (T3 G) (off3 G) dw2 (2 * Δ2 + 2 * K2 Δ1 Δ2 ρ) Δ1 hdw2len (T3_refs G)
      (fun t ht w hw => by
        simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
        obtain ⟨i', rfl⟩ := ht
        simp only [List.mem_map] at hw
        obtain ⟨r, _, rfl⟩ := hw
        exact hD2 r)
      (fun t ht => by
        simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
        obtain ⟨i', rfl⟩ := ht
        simp only [List.length_map]
        rw [len_filter_eq (fun r => G.a i' r), hdeg.1 i'])
      i.val (by simp [T3])
    rw [← hdw3] at this
    simpa [Qw] using this
  have hD1_3 : ∀ ℓ : Fin m, dw3.getD (Zw G ℓ) 0 ≤ 2 * Δ2 := by
    intro ℓ
    rw [hdw3, drun_prefix dw2 _ _ (by have := Zw_lt G ℓ; omega),
      hdw2, drun_prefix dw1 _ _ (by have := Zw_lt G ℓ; omega)]
    exact hD1 ℓ
  have hwd : (circ G).wireDepths = drun dw3 (blocks (T4 G) (off4 G)) := by
    show drun dinit (gts G) = _
    rw [gts, drun_append, drun_append, drun_append]
  unfold BoolCircuit.depth
  rw [hwd]
  apply foldr_max_le
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  have ho' : o ∈ bouts (T4 G) (off4 G) := ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho'
  have hk' : k < (T4 G).length := by rw [bouts_length] at hk; exact hk
  rw [← List.getD_eq_getElem _ 0 hk]
  exact blocks_depth (T4 G) (off4 G) dw3 (2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1) (Δ1 + 1) hdw3len (T4_refs G)
    (fun t ht w hw => by
      simp only [T4, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i', rfl⟩ := ht
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨ℓ, _, rfl⟩ | rfl
      · have := hD1_3 ℓ; omega
      · exact hD3 i')
    (fun t ht => by
      simp only [T4, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i', rfl⟩ := ht
      simp only [List.length_append, List.length_map, List.length_singleton]
      rw [len_filter_eq (fun ℓ => G.b i' ℓ), hdeg.2.2.1 i'])
    k hk'

lemma circ_size (G : ZGraph n m) (Δ1 Δ2 : ℕ) (ρ : ℝ) (hnm : (n : ℝ) = ρ * m)
    (hdeg : G.HasDegrees Δ1 Δ2) :
    (circ G).size ≤ (n + m) * (bsz Δ2 + bsz (K2 Δ1 Δ2 ρ) + bsz Δ1 + bsz (Δ1 + 1)) := by
  show (gts G).length ≤ _
  simp only [gts, List.length_append, blocks_length]
  have s1 : ((T1 G).map fun t => bsz t.1.length).sum ≤ m * bsz Δ2 := by
    have := List.sum_le_card_nsmul ((T1 G).map fun t => bsz t.1.length) (bsz Δ2) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T1, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨ℓ, rfl⟩ := ht
      simp only [Dl, List.length_map]
      rw [len_filter_eq (fun r => G.d ℓ r), hdeg.2.2.2.2.1 ℓ])
    simpa [T1] using this
  have s2 : ((T2 G).map fun t => bsz t.1.length).sum ≤ m * bsz (K2 Δ1 Δ2 ρ) := by
    have := List.sum_le_card_nsmul ((T2 G).map fun t => bsz t.1.length) (bsz (K2 Δ1 Δ2 ρ)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T2, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨r, rfl⟩ := ht
      exact bsz_mono (len_Hr G Δ1 Δ2 ρ hnm hdeg r))
    simpa [T2] using this
  have s3 : ((T3 G).map fun t => bsz t.1.length).sum ≤ n * bsz Δ1 := by
    have := List.sum_le_card_nsmul ((T3 G).map fun t => bsz t.1.length) (bsz Δ1) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i, rfl⟩ := ht
      simp only [List.length_map]
      rw [len_filter_eq (fun r => G.a i r), hdeg.1 i])
    simpa [T3] using this
  have s4 : ((T4 G).map fun t => bsz t.1.length).sum ≤ n * bsz (Δ1 + 1) := by
    have := List.sum_le_card_nsmul ((T4 G).map fun t => bsz t.1.length) (bsz (Δ1 + 1)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T4, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i, rfl⟩ := ht
      simp only [List.length_append, List.length_map, List.length_singleton]
      rw [len_filter_eq (fun ℓ => G.b i ℓ), hdeg.2.2.1 i])
    simpa [T4] using this
  nlinarith

end C54

open C54 in
theorem solution54c (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σx : Fin m → ZMod 2, Φ.eval (toBits σx) = toBits (G.alg4 σx) := by
  refine ⟨((2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 + 2 * (Δ1 + 1) +
      (bsz Δ2 + bsz (K2 Δ1 Δ2 ρ) + bsz Δ1 + bsz (Δ1 + 1)) : ℕ) : ℝ), ?_⟩
  intro n m hnm G hdeg
  refine ⟨circ G, ?_, ?_, circ_eval G⟩
  · have := circ_depth G Δ1 Δ2 ρ hnm hdeg
    have h' : (circ G).depth ≤ 2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 + 2 * (Δ1 + 1) +
        (bsz Δ2 + bsz (K2 Δ1 Δ2 ρ) + bsz Δ1 + bsz (Δ1 + 1)) := by omega
    exact_mod_cast h'
  · have := circ_size G Δ1 Δ2 ρ hnm hdeg
    have h' : (circ G).size ≤ (2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 + 2 * (Δ1 + 1) +
        (bsz Δ2 + bsz (K2 Δ1 Δ2 ρ) + bsz Δ1 + bsz (Δ1 + 1))) * (n + m) := by
      nlinarith
    have h'' : ((circ G).size : ℝ) ≤ ((2 * Δ2 + 2 * K2 Δ1 Δ2 ρ + 2 * Δ1 + 2 * (Δ1 + 1) +
        (bsz Δ2 + bsz (K2 Δ1 Δ2 ρ) + bsz Δ1 + bsz (Δ1 + 1)) : ℕ) : ℝ) * ((n + m : ℕ) : ℝ) := by
      exact_mod_cast h'
    push_cast at h'' ⊢
    linarith

/-- **Proposition 5.4** (arXiv:2603.04543v2, p. 31). The parallel error-reduction algorithm for
Z errors (Algorithm 4) may be run in constant depth and with a linear total number of gates:
for fixed degrees and ratio `ρ = n/m` there is `C` such that for every Z-graph with these
degrees a Boolean circuit of fan-in two, depth `≤ C` and size `≤ C (n + m)` computes
`σx ↦ Z̃Res`. -/
theorem solution (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σx : Fin m → ZMod 2, Φ.eval (toBits σx) = toBits (G.alg4 σx) :=
  solution54c Δ1 Δ2 ρ
