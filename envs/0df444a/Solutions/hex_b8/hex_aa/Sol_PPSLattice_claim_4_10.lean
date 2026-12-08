-- Prove2me | solution 1 for PPSLattice.claim_4_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:10:58.96533+00:00
-- url     : https://prove2.me/submissions/1665f08f-5a25-4398-99c0-fd172ba90849

import Mathlib
import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_eb.hex_c4.Def_PPSLattice_circSize
import Definitions.hex_66.hex_68.Def_PPSLattice_circDepth
import Definitions.hex_18.hex_26.Def_PPSLattice_encvec
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PPS410
open PPSLattice

/-! ### Generic straight-line evaluation -/

def run {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs : List (ℕ × ℕ)) : List α :=
  gs.foldl (fun ws g => ws ++ [f ws g]) init

lemma foldl_ext {α : Type} (f : List α → ℕ × ℕ → α) (t : List (ℕ × ℕ)) :
    ∀ l, ∃ r, t.foldl (fun ws g => ws ++ [f ws g]) l = l ++ r := by
  induction t with
  | nil => intro l; exact ⟨[], by simp⟩
  | cons a t ih =>
    intro l
    obtain ⟨r, hr⟩ := ih (l ++ [f l a])
    exact ⟨[f l a] ++ r, by simp [hr]⟩

lemma foldl_len {α : Type} (f : List α → ℕ × ℕ → α) (t : List (ℕ × ℕ)) :
    ∀ l, (t.foldl (fun ws g => ws ++ [f ws g]) l).length = l.length + t.length := by
  induction t with
  | nil => intro l; simp
  | cons a t ih => intro l; rw [List.foldl_cons, ih]; simp; omega

lemma run_len {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs : List (ℕ × ℕ)) :
    (run f init gs).length = init.length + gs.length := foldl_len f gs init

lemma run_append {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs t : List (ℕ × ℕ)) :
    run f init (gs ++ t) = t.foldl (fun ws g => ws ++ [f ws g]) (run f init gs) :=
  List.foldl_append

lemma run_stable {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs t : List (ℕ × ℕ))
    (w : ℕ) (d : α) (hw : w < init.length + gs.length) :
    (run f init (gs ++ t)).getD w d = (run f init gs).getD w d := by
  rw [run_append]
  obtain ⟨r, hr⟩ := foldl_ext f t (run f init gs)
  rw [hr, List.getD_append _ _ _ _ (by rw [run_len]; exact hw)]

lemma run_new {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs : List (ℕ × ℕ))
    (g : ℕ × ℕ) (d : α) :
    (run f init (gs ++ [g])).getD (init.length + gs.length) d = f (run f init gs) g := by
  rw [run_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [List.getD_append_right _ _ _ _ (by rw [run_len]), run_len]
  simp

lemma run_out {α : Type} (f : List α → ℕ × ℕ → α) (init : List α) (gs : List (ℕ × ℕ))
    (w : ℕ) (d : α) (hw : init.length + gs.length ≤ w) : (run f init gs).getD w d = d :=
  List.getD_eq_default _ _ (by rw [run_len]; exact hw)

def fV (ws : List Bool) (g : ℕ × ℕ) : Bool := !(ws.getD g.1 false && ws.getD g.2 false)
def fD (ds : List ℕ) (g : ℕ × ℕ) : ℕ := 1 + max (ds.getD g.1 0) (ds.getD g.2 0)

def V (x : List Bool) (gs : List (ℕ × ℕ)) (w : ℕ) : Bool := (run fV x gs).getD w false
def D (k : ℕ) (gs : List (ℕ × ℕ)) (w : ℕ) : ℕ := (run fD (List.replicate k 0) gs).getD w 0

def Ext (gs gs' : List (ℕ × ℕ)) : Prop := ∃ t, gs' = gs ++ t

lemma Ext.refl (gs : List (ℕ × ℕ)) : Ext gs gs := ⟨[], by simp⟩
lemma Ext.trans {a b c : List (ℕ × ℕ)} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨t1, rfl⟩ := h1; obtain ⟨t2, rfl⟩ := h2; exact ⟨t1 ++ t2, by simp⟩
lemma Ext.len {a b : List (ℕ × ℕ)} (h : Ext a b) : a.length ≤ b.length := by
  obtain ⟨t, rfl⟩ := h; simp

section
variable (x : List Bool) (k : ℕ) (hx : x.length = k)
include hx

lemma V_ext {gs gs' : List (ℕ × ℕ)} (h : Ext gs gs') {w : ℕ} (hw : w < k + gs.length) :
    V x gs' w = V x gs w := by
  obtain ⟨t, rfl⟩ := h
  exact run_stable _ _ _ _ _ _ (by rw [hx]; exact hw)

lemma V_new (gs : List (ℕ × ℕ)) (a b : ℕ) :
    V x (gs ++ [(a, b)]) (k + gs.length) = !(V x gs a && V x gs b) := by
  unfold V; rw [← hx, run_new]; rfl

lemma V_out (gs : List (ℕ × ℕ)) (w : ℕ) (hw : k + gs.length ≤ w) : V x gs w = false :=
  run_out _ _ _ _ _ (by rw [hx]; exact hw)

lemma V_input (gs : List (ℕ × ℕ)) (j : ℕ) (hj : j < k) : V x gs j = x.getD j false := by
  have := V_ext x k hx (gs := []) (gs' := gs) ⟨gs, by simp⟩ (w := j) (by simp; exact hj)
  rw [this]; rfl

end

lemma D_ext (k : ℕ) {gs gs' : List (ℕ × ℕ)} (h : Ext gs gs') {w : ℕ} (hw : w < k + gs.length) :
    D k gs' w = D k gs w := by
  obtain ⟨t, rfl⟩ := h
  exact run_stable _ _ _ _ _ _ (by simp; exact hw)

lemma D_new (k : ℕ) (gs : List (ℕ × ℕ)) (a b : ℕ) :
    D k (gs ++ [(a, b)]) (k + gs.length) = 1 + max (D k gs a) (D k gs b) := by
  unfold D
  have := run_new fD (List.replicate k 0) gs (a, b) 0
  rw [List.length_replicate] at this
  rw [this]; rfl

lemma D_out (k : ℕ) (gs : List (ℕ × ℕ)) (w : ℕ) (hw : k + gs.length ≤ w) : D k gs w = 0 :=
  run_out _ _ _ _ _ (by simp; exact hw)

lemma D_input (k : ℕ) (gs : List (ℕ × ℕ)) (j : ℕ) (hj : j < k) : D k gs j = 0 := by
  have := D_ext k (gs := []) (gs' := gs) ⟨gs, by simp⟩ (w := j) (by simp; exact hj)
  rw [this]; unfold D run; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]

/-! ### Gates and trees -/

def bop (op a b : Bool) : Bool := if op then (a || b) else (a && b)
def comb (op : Bool) (l : List ℕ) (v : ℕ → Bool) : Bool := if op then l.any v else l.all v

lemma comb_nil (op : Bool) (v : ℕ → Bool) : comb op [] v = (!op) := by
  cases op <;> rfl
lemma comb_cons (op : Bool) (a : ℕ) (l : List ℕ) (v : ℕ → Bool) :
    comb op (a :: l) v = bop op (v a) (comb op l v) := by
  cases op <;> simp [comb, bop]
lemma comb_congr (op : Bool) (l : List ℕ) (v v' : ℕ → Bool) (h : ∀ w ∈ l, v w = v' w) :
    comb op l v = comb op l v' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [comb_cons, comb_cons, h a (by simp), ih (fun w hw => h w (by simp [hw]))]

section
variable (x : List Bool) (k : ℕ) (hx : x.length = k)
include hx

lemma gateOp_spec (op : Bool) (gs : List (ℕ × ℕ)) (a b : ℕ) (ha : a < k + gs.length)
    (hb : b < k + gs.length) :
    Ext gs (gateOp k op gs a b).1 ∧ (gateOp k op gs a b).2 < k + (gateOp k op gs a b).1.length ∧
    (gateOp k op gs a b).1.length ≤ gs.length + 3 ∧
    V x (gateOp k op gs a b).1 (gateOp k op gs a b).2 = bop op (V x gs a) (V x gs b) ∧
    D k (gateOp k op gs a b).1 (gateOp k op gs a b).2 ≤ max (D k gs a) (D k gs b) + 2 := by
  cases op
  · -- AND: (a,b), (w,w)
    have e1 : (gateOp k false gs a b).1 = (gs ++ [(a, b)]) ++ [(k + gs.length, k + gs.length)] := by
      simp [gateOp]
    have e2 : (gateOp k false gs a b).2 = k + (gs ++ [(a, b)]).length := by
      simp [gateOp]; omega
    rw [e1, e2]
    refine ⟨⟨[(a, b), (k + gs.length, k + gs.length)], by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [V_new x k hx]
      have h1 : k + gs.length = k + gs.length := rfl
      rw [show (k + gs.length) = k + gs.length from rfl]
      have := V_new x k hx gs a b
      simp only [bop]
      have hv : V x (gs ++ [(a, b)]) (k + gs.length) = !(V x gs a && V x gs b) := this
      rw [hv]; cases V x gs a <;> cases V x gs b <;> rfl
    · rw [D_new, D_new]; omega
  · -- OR: (a,a), (b,b), (w, w+1)
    set w := k + gs.length with hw
    have e1 : (gateOp k true gs a b).1 =
        ((gs ++ [(a, a)]) ++ [(b, b)]) ++ [(w, w + 1)] := by simp [gateOp, hw]
    have e2 : (gateOp k true gs a b).2 = k + ((gs ++ [(a, a)]) ++ [(b, b)]).length := by
      simp [gateOp, hw]; omega
    rw [e1, e2]
    refine ⟨⟨[(a, a), (b, b), (w, w + 1)], by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [V_new x k hx]
      have l1 : k + (gs ++ [(a, a)]).length = w + 1 := by simp [hw]; omega
      have v0 : V x ((gs ++ [(a, a)]) ++ [(b, b)]) w = !(V x gs a && V x gs a) := by
        rw [V_ext x k hx ⟨_, rfl⟩ (by simp [hw]), hw, V_new x k hx]
      have v1 : V x ((gs ++ [(a, a)]) ++ [(b, b)]) (w + 1) = !(V x gs b && V x gs b) := by
        rw [← l1, V_new x k hx, V_ext x k hx ⟨_, rfl⟩ (by omega)]
      rw [v0, v1]; simp only [bop]
      cases V x gs a <;> cases V x gs b <;> rfl
    · rw [D_new]
      have l1 : k + (gs ++ [(a, a)]).length = w + 1 := by simp [hw]; omega
      have d0 : D k ((gs ++ [(a, a)]) ++ [(b, b)]) w = 1 + max (D k gs a) (D k gs a) := by
        rw [D_ext k ⟨_, rfl⟩ (by simp [hw]), hw, D_new]
      have d1 : D k ((gs ++ [(a, a)]) ++ [(b, b)]) (w + 1) = 1 + max (D k gs b) (D k gs b) := by
        rw [← l1, D_new, D_ext k ⟨_, rfl⟩ (by omega)]
      rw [d0, d1]; omega

end


section
variable (x : List Bool) (k : ℕ) (hx : x.length = k)
include hx

lemma bop_assoc (op a b c : Bool) : bop op a (bop op b c) = bop op (bop op a b) c := by
  cases op <;> cases a <;> cases b <;> cases c <;> rfl

theorem tl_spec (op : Bool) (M : ℕ) : ∀ (gs : List (ℕ × ℕ)) (ws : List ℕ),
    (∀ w ∈ ws, w < k + gs.length) → (∀ w ∈ ws, D k gs w ≤ M) →
    Ext gs (treeLevel k op gs ws).1 ∧
    (∀ w ∈ (treeLevel k op gs ws).2, w < k + (treeLevel k op gs ws).1.length) ∧
    (treeLevel k op gs ws).2.length = (ws.length + 1) / 2 ∧
    (treeLevel k op gs ws).1.length + 3 * (treeLevel k op gs ws).2.length ≤
      gs.length + 3 * ws.length ∧
    (∀ w ∈ (treeLevel k op gs ws).2, D k (treeLevel k op gs ws).1 w ≤ M + 2) ∧
    comb op (treeLevel k op gs ws).2 (V x (treeLevel k op gs ws).1) = comb op ws (V x gs)
  | gs, [] => by
    intro _ _
    simp only [treeLevel]
    refine ⟨Ext.refl _, by simp, by simp, by simp, by simp, by simp⟩
  | gs, [a] => by
    intro h1 h2
    simp only [treeLevel]
    refine ⟨Ext.refl _, h1, by simp, le_refl _, fun w hw => (h2 w hw).trans (by omega), by simp⟩
  | gs, a :: b :: rest => by
    intro h1 h2
    have ha := h1 a (by simp)
    have hb := h1 b (by simp)
    obtain ⟨pE, pw, pl, pv, pd⟩ := gateOp_spec x k hx op gs a b ha hb
    set p := gateOp k op gs a b with hp
    have hr1 : ∀ w ∈ rest, w < k + p.1.length := fun w hw =>
      lt_of_lt_of_le (h1 w (by simp [hw])) (by have := pE.len; omega)
    have hr2 : ∀ w ∈ rest, D k p.1 w ≤ M := fun w hw => by
      rw [D_ext k pE (h1 w (by simp [hw]))]; exact h2 w (by simp [hw])
    obtain ⟨rE, rw', rl, rs, rd, rv⟩ := tl_spec op M p.1 rest hr1 hr2
    set r := treeLevel k op p.1 rest with hr
    have heq : treeLevel k op gs (a :: b :: rest) = (r.1, p.2 :: r.2) := by
      simp only [treeLevel, hr, hp]
    rw [heq]
    dsimp only
    refine ⟨pE.trans rE, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact lt_of_lt_of_le pw (by have := rE.len; omega)
      · exact rw' w hw
    · simp only [List.length_cons, rl]; omega
    · have := rs; have := pl; simp only [List.length_cons]; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [D_ext k rE pw]
        have e1 := h2 a (by simp)
        have e2 := h2 b (by simp)
        exact pd.trans (by omega)
      · exact rd w hw
    · rw [comb_cons, rv, V_ext x k hx rE pw, pv, comb_cons, comb_cons,
        comb_congr op rest (V x p.1) (V x gs) (fun w hw => V_ext x k hx pE
          (h1 w (by simp [hw]))), bop_assoc x k hx]

theorem tr_spec (op : Bool) : ∀ (j : ℕ) (M : ℕ) (gs : List (ℕ × ℕ)) (ws : List ℕ),
    1 ≤ ws.length → ws.length ≤ 2 ^ j →
    (∀ w ∈ ws, w < k + gs.length) → (∀ w ∈ ws, D k gs w ≤ M) →
    Ext gs (treeReduce k op j gs ws).1 ∧
    (treeReduce k op j gs ws).2.length = 1 ∧
    (∀ w ∈ (treeReduce k op j gs ws).2, w < k + (treeReduce k op j gs ws).1.length) ∧
    (treeReduce k op j gs ws).1.length + 3 ≤ gs.length + 3 * ws.length ∧
    (∀ w ∈ (treeReduce k op j gs ws).2, D k (treeReduce k op j gs ws).1 w ≤ M + 2 * j) ∧
    comb op (treeReduce k op j gs ws).2 (V x (treeReduce k op j gs ws).1) = comb op ws (V x gs)
  | 0, M, gs, ws => by
    intro hl1 hl2 h1 h2
    simp only [treeReduce]
    simp at hl2
    refine ⟨Ext.refl _, by omega, h1, by omega, by simpa using h2, by simp⟩
  | j + 1, M, gs, ws => by
    intro hl1 hl2 h1 h2
    obtain ⟨pE, pw, pl, ps, pd, pv⟩ := tl_spec x k hx op M gs ws h1 h2
    set p := treeLevel k op gs ws with hp
    have q1 : 1 ≤ p.2.length := by rw [pl]; omega
    have q2 : p.2.length ≤ 2 ^ j := by rw [pl, pow_succ] at *; omega
    obtain ⟨rE, rl, rw', rs, rd, rv⟩ := tr_spec op j (M + 2) p.1 p.2 q1 q2 pw pd
    have heq : treeReduce k op (j + 1) gs ws = treeReduce k op j p.1 p.2 := by
      simp only [treeReduce, hp]
    rw [heq]
    refine ⟨pE.trans rE, rl, rw', by omega, fun w hw => (rd w hw).trans (by omega), rv.trans pv⟩

end


/-! ### Literals, AND part, outer fold -/

def litStep (k s : ℕ) (p : List (ℕ × ℕ) × List ℕ) (j : ℕ) : List (ℕ × ℕ) × List ℕ :=
  if (s - 1).testBit j then (p.1, p.2 ++ [j]) else (p.1 ++ [(j, j)], p.2 ++ [k + p.1.length])

def andPart (k s : ℕ) (gs : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ :=
  if k = 0 then
    (((List.range k).foldl (litStep k s) (gs, [])).1 ++
      [(k + ((List.range k).foldl (litStep k s) (gs, [])).1.length,
        k + ((List.range k).foldl (litStep k s) (gs, [])).1.length)],
      k + ((List.range k).foldl (litStep k s) (gs, [])).1.length)
  else
    ((treeReduce k false (Nat.clog 2 k) ((List.range k).foldl (litStep k s) (gs, [])).1
        ((List.range k).foldl (litStep k s) (gs, [])).2).1,
     (treeReduce k false (Nat.clog 2 k) ((List.range k).foldl (litStep k s) (gs, [])).1
        ((List.range k).foldl (litStep k s) (gs, [])).2).2.headD 0)

def outerStep (k : ℕ) (acc : List (ℕ × ℕ) × List ℕ) (s : ℕ) : List (ℕ × ℕ) × List ℕ :=
  ((andPart k s acc.1).1, acc.2 ++ [(andPart k s acc.1).2])

def mt (x : List Bool) (k s : ℕ) : Bool :=
  (List.range k).all (fun j => x.getD j false == (s - 1).testBit j)

section
variable (x : List Bool) (k : ℕ) (hx : x.length = k)
include hx

theorem lit_spec (s : ℕ) (gs0 : List (ℕ × ℕ)) : ∀ m, m ≤ k →
    Ext gs0 ((List.range m).foldl (litStep k s) (gs0, [])).1 ∧
    ((List.range m).foldl (litStep k s) (gs0, [])).2.length = m ∧
    (∀ w ∈ ((List.range m).foldl (litStep k s) (gs0, [])).2,
      w < k + ((List.range m).foldl (litStep k s) (gs0, [])).1.length) ∧
    ((List.range m).foldl (litStep k s) (gs0, [])).1.length ≤ gs0.length + m ∧
    (∀ w ∈ ((List.range m).foldl (litStep k s) (gs0, [])).2,
      D k ((List.range m).foldl (litStep k s) (gs0, [])).1 w ≤ 1) ∧
    ((List.range m).foldl (litStep k s) (gs0, [])).2.all
        (V x ((List.range m).foldl (litStep k s) (gs0, [])).1) =
      (List.range m).all (fun j => x.getD j false == (s - 1).testBit j)
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil]
    refine ⟨Ext.refl _, rfl, by simp, by simp, by simp, by simp⟩
  | m + 1, hm => by
    obtain ⟨qE, ql, qw, qs, qd, qv⟩ := lit_spec s gs0 m (by omega)
    set q := (List.range m).foldl (litStep k s) (gs0, []) with hq
    have heq : (List.range (m + 1)).foldl (litStep k s) (gs0, []) = litStep k s q m := by
      rw [List.range_succ, List.foldl_append]; rfl
    rw [heq]
    have hmk : m < k := by omega
    unfold litStep
    split_ifs with hb
    · dsimp only
      refine ⟨qE, by simp [ql], ?_, by omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact qw w hw
        · simp at hw; omega
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact qd w hw
        · simp at hw; subst hw; rw [D_input k _ _ hmk]; omega
      · rw [List.all_append, qv, List.range_succ, List.all_append]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hb]
        rw [V_input x k hx _ _ hmk]
        cases x.getD m false <;> rfl
    · dsimp only
      have hlt : ∀ w ∈ q.2, w < k + q.1.length := qw
      refine ⟨qE.trans ⟨_, rfl⟩, by simp [ql], ?_, by simp; omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · have := qw w hw; simp; omega
        · simp at hw; simp; omega
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · rw [D_ext k ⟨_, rfl⟩ (qw w hw)]; exact qd w hw
        · simp at hw; subst hw; rw [D_new, D_input k _ _ hmk]; omega
      · have hc : q.2.all (V x (q.1 ++ [(m, m)])) = q.2.all (V x q.1) :=
          comb_congr false q.2 _ _ (fun w hw => V_ext x k hx ⟨[(m, m)], rfl⟩ (qw w hw))
        rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, V_new x k hx,
          V_input x k hx _ _ hmk, hc, qv]
        rw [List.range_succ, List.all_append]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [Bool.not_eq_true] at hb
        rw [hb]
        cases x.getD m false <;> rfl

end


section
variable (x : List Bool) (k : ℕ) (hx : x.length = k)
include hx

theorem and_spec (s : ℕ) (gs : List (ℕ × ℕ)) :
    Ext gs (andPart k s gs).1 ∧ (andPart k s gs).2 < k + (andPart k s gs).1.length ∧
    (andPart k s gs).1.length ≤ gs.length + 4 * k + 1 ∧
    D k (andPart k s gs).1 (andPart k s gs).2 ≤ 1 + 2 * Nat.clog 2 k ∧
    V x (andPart k s gs).1 (andPart k s gs).2 = mt x k s := by
  by_cases hk : k = 0
  · subst hk
    simp only [andPart, if_true, List.range_zero, List.foldl_nil]
    refine ⟨⟨_, rfl⟩, by simp, by simp, ?_, ?_⟩
    · rw [D_new, D_out 0 gs _ le_rfl]; simp
    · rw [V_new x 0 hx, V_out x 0 hx gs _ le_rfl]; rfl
  · obtain ⟨qE, ql, qw, qs, qd, qv⟩ := lit_spec x k hx s gs k le_rfl
    set q := (List.range k).foldl (litStep k s) (gs, []) with hq
    have h1 : 1 ≤ q.2.length := by rw [ql]; omega
    have h2 : q.2.length ≤ 2 ^ Nat.clog 2 k := by rw [ql]; exact Nat.le_pow_clog (by norm_num) k
    obtain ⟨tE, tl, tw, ts, td, tv⟩ := tr_spec x k hx false (Nat.clog 2 k) 1 q.1 q.2 h1 h2 qw qd
    set t := treeReduce k false (Nat.clog 2 k) q.1 q.2 with ht
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp tl
    have heq : andPart k s gs = (t.1, w) := by
      simp only [andPart, if_neg hk, ← hq, ← ht, hw, List.headD_cons]
    rw [heq]
    dsimp only
    refine ⟨qE.trans tE, tw w (by simp [hw]), by rw [ql] at ts; omega,
      td w (by simp [hw]), ?_⟩
    have : comb false t.2 (V x t.1) = V x t.1 w := by
      rw [hw]; simp [comb]
    rw [← this, tv]
    exact qv

/-- Invariant of the outer fold over a processed list `P`. -/
def Inv (acc : List (ℕ × ℕ) × List ℕ) (P : List ℕ) : Prop :=
  (∀ w ∈ acc.2, w < k + acc.1.length) ∧ acc.2.length = P.length ∧
  acc.1.length ≤ (4 * k + 1) * P.length ∧
  (∀ w ∈ acc.2, D k acc.1 w ≤ 1 + 2 * Nat.clog 2 k) ∧
  acc.2.any (V x acc.1) = P.any (mt x k)

theorem outer_spec : ∀ (L : List ℕ) (acc : List (ℕ × ℕ) × List ℕ) (P : List ℕ),
    Inv x k acc P → Inv x k (L.foldl (outerStep k) acc) (P ++ L)
  | [], acc, P, h => by simpa using h
  | s :: L, acc, P, h => by
    rw [List.foldl_cons, show P ++ s :: L = (P ++ [s]) ++ L by simp]
    apply outer_spec L
    obtain ⟨hw, hl, hs, hd, hv⟩ := h
    obtain ⟨rE, rw', rs, rd, rv⟩ := and_spec x k hx s acc.1
    unfold outerStep Inv
    dsimp only
    refine ⟨?_, by simp [hl], ?_, ?_, ?_⟩
    · intro w hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact lt_of_lt_of_le (hw w hw') (by have := rE.len; omega)
      · simp at hw'; rw [hw']; exact rw'
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.mul_add, Nat.mul_one]; omega
    · intro w hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · rw [D_ext k rE (hw w hw')]; exact hd w hw'
      · simp at hw'; rw [hw']; exact rd
    · have hc : acc.2.any (V x (andPart k s acc.1).1) = acc.2.any (V x acc.1) :=
        comb_congr true acc.2 _ _ (fun w hw' => V_ext x k hx rE (hw w hw'))
      rw [List.any_append, List.any_append, hc, hv]
      simp [rv]

end


lemma mc_eq (N : ℕ) (S : Finset ℕ) : memCircuit N S =
    if S = ∅ then
      { gates := ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).1,
        outs := [Nat.clog 2 N + ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).1.length] }
    else
      { gates := (treeReduce (Nat.clog 2 N) true (Nat.clog 2 S.card)
          ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).1
          ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).2).1,
        outs := [(treeReduce (Nat.clog 2 N) true (Nat.clog 2 S.card)
          ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).1
          ((S.sort (· ≤ ·)).foldl (outerStep (Nat.clog 2 N)) ([], [])).2).2.headD 0] } := rfl

lemma eval_eq (C : RestrictedDec.Circuit) (x : List Bool) : C.eval x = C.outs.map (V x C.gates) :=
  rfl

lemma depth_eq (k : ℕ) (C : RestrictedDec.Circuit) :
    circDepth k C = (C.outs.map (D k C.gates)).foldr max 0 := rfl

lemma fixedBits_getD (k a j : ℕ) (hj : j < k) :
    (AvoidPlast.fixedBits k a).getD j false = a.testBit j := by
  simp [AvoidPlast.fixedBits, List.getD_eq_getElem?_getD, hj]

lemma mt_iff (k a s : ℕ) (ha : a < 2 ^ k) (hs : s - 1 < 2 ^ k) :
    mt (AvoidPlast.fixedBits k a) k s = true ↔ a = s - 1 := by
  unfold mt
  rw [List.all_eq_true]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · have := h j (List.mem_range.mpr hj)
      rw [fixedBits_getD k a j hj] at this
      simpa using this
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro h j hj
    rw [fixedBits_getD k a j (List.mem_range.mp hj), h]
    simp

end PPS410

open PPSLattice

theorem solution : ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → ∀ S ⊆ Finset.Icc 1 N,
    (∀ i ∈ Finset.Icc 1 N, (memCircuit N S).eval (encvec N i) = [decide (i ∈ S)]) ∧
      circSize (memCircuit N S) ≤ C * (S.card + 1) * (Nat.clog 2 N + 1) ∧
      circDepth (Nat.clog 2 N) (memCircuit N S) ≤ C * (Nat.clog 2 N + 1) := by
  refine ⟨8, fun N hN S hS => ?_⟩
  set k := Nat.clog 2 N with hk
  have hN2 : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  have hxlen : ∀ i, (encvec N i).length = k := fun i => by simp [encvec, AvoidPlast.fixedBits, hk]
  by_cases hS0 : S = ∅
  · subst hS0
    rw [PPS410.mc_eq, if_pos rfl]
    simp only [Finset.sort_empty, List.foldl_nil, List.length_nil, add_zero]
    refine ⟨fun i hi => ?_, by simp [circSize], ?_⟩
    · rw [PPS410.eval_eq]
      simp only [List.map_cons, List.map_nil, Finset.notMem_empty, decide_false]
      rw [PPS410.V_out _ k (hxlen i) [] k (by simp)]
    · rw [PPS410.depth_eq]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      rw [PPS410.D_out k [] k (by simp)]; simp
  · rw [PPS410.mc_eq, if_neg hS0]
    set L := S.sort (· ≤ ·) with hL
    set perS := L.foldl (PPS410.outerStep k) ([], []) with hperS
    have hLlen : L.length = S.card := Finset.length_sort _
    have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    have hcardN : S.card ≤ N := by
      have := Finset.card_le_card hS; simpa using this
    have hInv : ∀ x : List Bool, x.length = k → PPS410.Inv x k perS L := by
      intro x hx
      have := PPS410.outer_spec x k hx L ([], []) [] ⟨by simp, by simp, by simp, by simp, by simp⟩
      simpa using this
    obtain ⟨Iw, Il, Is, Id, -⟩ := hInv (List.replicate k false) (by simp)
    have h1 : 1 ≤ perS.2.length := by rw [Il, hLlen]; exact hcard1
    have h2 : perS.2.length ≤ 2 ^ Nat.clog 2 S.card := by
      rw [Il, hLlen]; exact Nat.le_pow_clog (by norm_num) _
    have tspec := fun (x : List Bool) (hx : x.length = k) =>
      PPS410.tr_spec x k hx true (Nat.clog 2 S.card) (1 + 2 * Nat.clog 2 k) perS.1 perS.2 h1 h2 Iw Id
    obtain ⟨tE, tl, tw, ts, td, -⟩ := tspec (List.replicate k false) (by simp)
    set t := treeReduce k true (Nat.clog 2 S.card) perS.1 perS.2 with ht
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp tl
    rw [hw, List.headD_cons]
    have hck : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hcS : Nat.clog 2 S.card ≤ k := Nat.clog_mono_right 2 hcardN
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [PPS410.eval_eq]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      obtain ⟨-, -, -, -, -, tv⟩ := tspec (encvec N i) (hxlen i)
      obtain ⟨-, -, -, -, Iv⟩ := hInv (encvec N i) (hxlen i)
      have e1 : PPS410.V (encvec N i) t.1 w = PPS410.comb true t.2 (PPS410.V (encvec N i) t.1) := by
        rw [hw]; simp [PPS410.comb]
      rw [e1, tv]
      simp only [PPS410.comb, if_true]
      rw [Iv]
      have hi' := Finset.mem_Icc.mp hi
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨s, hsL, hs⟩
        have hsS : s ∈ S := (Finset.mem_sort _).mp hsL
        have hs' := Finset.mem_Icc.mp (hS hsS)
        have := (PPS410.mt_iff k (i - 1) s (by omega) (by omega)).mp hs
        have : i = s := by omega
        rw [this]; exact hsS
      · intro hiS
        refine ⟨i, (Finset.mem_sort _).mpr hiS, ?_⟩
        exact (PPS410.mt_iff k (i - 1) i (by omega) (by omega)).mpr rfl
    · unfold circSize
      dsimp only
      have := Nat.mul_le_mul_right (S.card + 1) (show 4 * (k + 1) ≤ 8 * (k + 1) by omega)
      have h5 : (4 * k + 1) * S.card + 3 * S.card ≤ 4 * (k + 1) * S.card := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h6 := Nat.mul_le_mul_left (4 * (k + 1)) (show S.card ≤ S.card + 1 by omega)
      rw [hLlen] at Is
      calc t.1.length ≤ (4 * k + 1) * S.card + 3 * S.card := by omega
        _ ≤ 4 * (k + 1) * (S.card + 1) := h5.trans h6
        _ ≤ 8 * (S.card + 1) * (k + 1) := by
          rw [Nat.mul_right_comm 8]; nlinarith
    · rw [PPS410.depth_eq]
      dsimp only
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have := td w (by simp [hw])
      rw [Nat.max_zero]
      omega
