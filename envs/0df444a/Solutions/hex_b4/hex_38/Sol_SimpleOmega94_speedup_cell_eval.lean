-- Prove2me | solution 1 for SimpleOmega94.speedup_cell_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T17:23:49.888633+00:00
-- url     : https://prove2.me/submissions/fc9f3c88-736d-47d1-a88a-55d8c3d273c6

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_0c.hex_09.Thm_SimpleOmega94_trace_network
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupCellEval

/-! ## Section 1: Verified fan-in-2 Boolean circuit builder (`BCirc`) -/

private structure BGate where
  a : ℕ
  b : ℕ
  fn : Bool → Bool → Bool

private def evalRev (ℓ : ℕ) (x : Fin ℓ → Bool) : List BGate → ℕ → Bool
  | [], j => if h : j < ℓ then x ⟨j, h⟩ else false
  | g :: gs, j =>
    let v := evalRev ℓ x gs
    if j = ℓ + 1 + gs.length then g.fn (v g.a) (v g.b) else v j

private lemma evalRev_cons_old {ℓ : ℕ} (x : Fin ℓ → Bool) (g : BGate) (gs : List BGate)
    (j : ℕ) (hj : j < ℓ + 1 + gs.length) :
    evalRev ℓ x (g :: gs) j = evalRev ℓ x gs j := by
  simp only [evalRev]; rw [if_neg (by omega)]

private lemma evalRev_cons_new {ℓ : ℕ} (x : Fin ℓ → Bool) (g : BGate) (gs : List BGate) :
    evalRev ℓ x (g :: gs) (ℓ + 1 + gs.length) =
      g.fn (evalRev ℓ x gs g.a) (evalRev ℓ x gs g.b) := by
  simp only [evalRev, ite_true]

private lemma evalRev_append_old {ℓ : ℕ} (x : Fin ℓ → Bool) (pre gs : List BGate)
    (j : ℕ) (hj : j < ℓ + 1 + gs.length) :
    evalRev ℓ x (pre ++ gs) j = evalRev ℓ x gs j := by
  induction pre with
  | nil => rfl
  | cons g pre ih =>
    rw [List.cons_append, evalRev_cons_old x g (pre ++ gs) j (by simp; omega), ih]

private def Bwf (ℓ : ℕ) : List BGate → Prop
  | [] => True
  | g :: gs => g.a < ℓ + 1 + gs.length ∧ g.b < ℓ + 1 + gs.length ∧ Bwf ℓ gs

private structure BCirc (ℓ : ℕ) where
  gates : List BGate
  wf : Bwf ℓ gates

private abbrev BCirc.len {ℓ : ℕ} (c : BCirc ℓ) : ℕ := c.gates.length

private def BCirc.eval {ℓ : ℕ} (c : BCirc ℓ) (x : Fin ℓ → Bool) (j : ℕ) : Bool :=
  evalRev ℓ x c.gates j

private def BCirc.Ext {ℓ : ℕ} (c₁ c₂ : BCirc ℓ) : Prop :=
  ∃ pre, c₂.gates = pre ++ c₁.gates

private lemma BCirc.Ext.refl {ℓ : ℕ} (c : BCirc ℓ) : c.Ext c := ⟨[], rfl⟩

private lemma BCirc.Ext.trans {ℓ : ℕ} {c₁ c₂ c₃ : BCirc ℓ}
    (h12 : c₁.Ext c₂) (h23 : c₂.Ext c₃) : c₁.Ext c₃ := by
  rcases h12 with ⟨p1, hp1⟩; rcases h23 with ⟨p2, hp2⟩
  exact ⟨p2 ++ p1, by rw [hp2, hp1, List.append_assoc]⟩

private lemma BCirc.Ext.le_len {ℓ : ℕ} {c₁ c₂ : BCirc ℓ} (h : c₁.Ext c₂) :
    c₁.len ≤ c₂.len := by
  rcases h with ⟨pre, hp⟩; rw [BCirc.len, BCirc.len, hp, List.length_append]; omega

private lemma BCirc.Ext.eval_mono {ℓ : ℕ} {c₁ c₂ : BCirc ℓ} (h : c₁.Ext c₂)
    (x : Fin ℓ → Bool) (j : ℕ) (hj : j < ℓ + 1 + c₁.len) :
    c₂.eval x j = c₁.eval x j := by
  rcases h with ⟨pre, hp⟩
  unfold BCirc.eval; rw [hp]
  exact evalRev_append_old x pre c₁.gates j hj

private def BCirc.empty (ℓ : ℕ) : BCirc ℓ := ⟨[], trivial⟩

private lemma BCirc.empty_eval_input {ℓ : ℕ} (x : Fin ℓ → Bool) (i : Fin ℓ) :
    (BCirc.empty ℓ).eval x i.1 = x i := by
  simp [BCirc.empty, BCirc.eval, evalRev, i.2]

private lemma BCirc.empty_eval_false {ℓ : ℕ} (x : Fin ℓ → Bool) :
    (BCirc.empty ℓ).eval x ℓ = false := by
  simp [BCirc.empty, BCirc.eval, evalRev]

private def BCirc.push {ℓ : ℕ} (c : BCirc ℓ) (fn : Bool → Bool → Bool)
    (a b : ℕ) (ha : a < ℓ + 1 + c.len) (hb : b < ℓ + 1 + c.len) : BCirc ℓ :=
  ⟨⟨a, b, fn⟩ :: c.gates, ⟨ha, hb, c.wf⟩⟩

private lemma BCirc.push_ext {ℓ : ℕ} (c : BCirc ℓ) (fn a b ha hb) :
    c.Ext (c.push fn a b ha hb) := ⟨[⟨a, b, fn⟩], rfl⟩

private lemma BCirc.push_len {ℓ : ℕ} (c : BCirc ℓ) (fn a b ha hb) :
    (c.push fn a b ha hb).len = c.len + 1 := rfl

private lemma BCirc.push_eval_new {ℓ : ℕ} (c : BCirc ℓ) (fn a b ha hb) (x : Fin ℓ → Bool) :
    (c.push fn a b ha hb).eval x (ℓ + 1 + c.len) = fn (c.eval x a) (c.eval x b) :=
  evalRev_cons_new x ⟨a, b, fn⟩ c.gates

private lemma Bwf_get {ℓ : ℕ} :
    ∀ (gs : List BGate), Bwf ℓ gs →
      ∀ (i : ℕ) (hi : i < gs.length),
        let g := gs[gs.length - 1 - i]'(by omega)
        g.a < ℓ + 1 + i ∧ g.b < ℓ + 1 + i
  | [], _, i, hi => by simp at hi
  | g :: gs, ⟨ha, hb, hwf⟩, i, hi => by
    simp only [List.length_cons] at hi ⊢
    by_cases hlast : i = gs.length
    · subst hlast
      have hidx : gs.length + 1 - 1 - gs.length = 0 := by omega
      simp only [hidx, List.getElem_cons_zero]
      exact ⟨ha, hb⟩
    · have hi' : i < gs.length := by omega
      have hsub : gs.length + 1 - 1 - i = (gs.length - 1 - i) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
      exact Bwf_get gs hwf i hi'

private lemma evalRev_eq_foldl {ℓ : ℕ} (c : BCirc ℓ) :
    ∃ (in1 in2 : Fin c.len → ℕ)
      (hin1 : ∀ i : Fin c.len, in1 i < ℓ + 1 + i.1)
      (hin2 : ∀ i : Fin c.len, in2 i < ℓ + 1 + i.1)
      (gateFn : Fin c.len → Bool → Bool → Bool),
      ∀ (x : Fin ℓ → Bool) (j : Fin (ℓ + 1 + c.len)),
        Fin.foldl c.len
          (fun wv i =>
            Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
              (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                        (wv ⟨in2 i, by have := hin2 i; omega⟩)))
          (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false) j =
        c.eval x j.1 := by
  let in1 : Fin c.len → ℕ := fun i => (c.gates[c.gates.length - 1 - i.1]'(by have := i.2; dsimp only [BCirc.len] at this; omega)).a
  let in2 : Fin c.len → ℕ := fun i => (c.gates[c.gates.length - 1 - i.1]'(by have := i.2; dsimp only [BCirc.len] at this; omega)).b
  let gateFn : Fin c.len → Bool → Bool → Bool := fun i => (c.gates[c.gates.length - 1 - i.1]'(by have := i.2; dsimp only [BCirc.len] at this; omega)).fn
  have hin1 : ∀ i : Fin c.len, in1 i < ℓ + 1 + i.1 := fun i => (Bwf_get c.gates c.wf i.1 i.2).1
  have hin2 : ∀ i : Fin c.len, in2 i < ℓ + 1 + i.1 := fun i => (Bwf_get c.gates c.wf i.1 i.2).2
  refine ⟨in1, in2, hin1, hin2, gateFn, fun x j => ?_⟩
  have hprefix : ∀ (k : ℕ) (hk : k ≤ c.len) (j : Fin (ℓ + 1 + c.len)),
      Fin.foldl k
        (fun wv (i : Fin k) =>
          Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
            (gateFn ⟨i.1, by omega⟩
              (wv ⟨in1 ⟨i.1, by omega⟩, by have := hin1 ⟨i.1, by omega⟩; omega⟩)
              (wv ⟨in2 ⟨i.1, by omega⟩, by have := hin2 ⟨i.1, by omega⟩; omega⟩)))
        (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false) j =
      evalRev ℓ x (c.gates.drop (c.gates.length - k)) j.1 := by
    intro k
    induction k with
    | zero =>
      intro hk j
      simp only [Fin.foldl_zero, Nat.sub_zero, List.drop_length, evalRev]
    | succ k ih =>
      intro hk j
      rw [Fin.foldl_succ_last]
      have hk' : k + 1 ≤ c.gates.length := hk
      have hdrop : c.gates.drop (c.gates.length - (k + 1)) =
          (c.gates[c.gates.length - 1 - k]'(by omega)) :: c.gates.drop (c.gates.length - k) := by
        have hidx : c.gates.length - (k + 1) = c.gates.length - 1 - k := by omega
        have hidx2 : c.gates.length - (k + 1) + 1 = c.gates.length - k := by omega
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        · congr 1
        · rw [hidx2]
      rw [hdrop]
      have hlen_drop : (c.gates.drop (c.gates.length - k)).length = k := by
        rw [List.length_drop]; omega
      simp only [Fin.val_last, Fin.val_castSucc, Function.update, evalRev, hlen_drop]
      by_cases hjeq : j = ⟨ℓ + 1 + k, by omega⟩
      · subst hjeq
        simp only [dite_true, ite_true]
        have ha := ih (by omega) ⟨in1 ⟨k, by omega⟩, by have := hin1 ⟨k, by omega⟩; omega⟩
        have hb := ih (by omega) ⟨in2 ⟨k, by omega⟩, by have := hin2 ⟨k, by omega⟩; omega⟩
        rw [ha, hb]
      · have hjne : j.1 ≠ ℓ + 1 + k := fun heq => hjeq (Fin.ext heq)
        simp only [hjeq, dite_false, hjne, ite_false]
        exact ih (by omega) j
  simpa [BCirc.eval, BCirc.len] using hprefix c.len le_rfl j

/-! ### Existential circuit combinators -/

private lemma mk_bin {ℓ : ℕ} (c : BCirc ℓ) (fn : Bool → Bool → Bool) (a b : ℕ)
    (ha : a < ℓ + 1 + c.len) (hb : b < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + 1 ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = fn (c.eval x a) (c.eval x b) := by
  let c' := c.push fn a b ha hb
  exact ⟨c', ℓ + 1 + c.len, c.push_ext fn a b ha hb, by simp [c', BCirc.push_len],
    by simp [c', BCirc.push_len], fun x => c.push_eval_new fn a b ha hb x⟩

private lemma mk_const {ℓ : ℕ} (c : BCirc ℓ) (b : Bool) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + 1 ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = b := by
  obtain ⟨c', w, hext, hlen, hw, hev⟩ := mk_bin c (fun _ _ => b) ℓ ℓ (by omega) (by omega)
  exact ⟨c', w, hext, hlen, hw, hev⟩

private lemma mk_not {ℓ : ℕ} (c : BCirc ℓ) (a : ℕ) (ha : a < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + 1 ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = !(c.eval x a) := by
  obtain ⟨c', w, hext, hlen, hw, hev⟩ := mk_bin c (fun u _ => !u) a a ha ha
  exact ⟨c', w, hext, hlen, hw, hev⟩

private lemma mk_mux {ℓ : ℕ} (c : BCirc ℓ) (sel t f : ℕ)
    (hs : sel < ℓ + 1 + c.len) (ht : t < ℓ + 1 + c.len) (hf : f < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + 3 ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = if c.eval x sel then c.eval x t else c.eval x f := by
  obtain ⟨c1, w1, e1, l1, hw1, ev1⟩ := mk_bin c (fun s u => s && u) sel t hs ht
  have hs1 : sel < ℓ + 1 + c1.len := lt_of_lt_of_le hs (by have := e1.le_len; omega)
  have hf1 : f < ℓ + 1 + c1.len := lt_of_lt_of_le hf (by have := e1.le_len; omega)
  obtain ⟨c2, w2, e2, l2, hw2, ev2⟩ := mk_bin c1 (fun s u => (!s) && u) sel f hs1 hf1
  have hw1' : w1 < ℓ + 1 + c2.len := lt_of_lt_of_le hw1 (by have := e2.le_len; omega)
  obtain ⟨c3, w3, e3, l3, hw3, ev3⟩ := mk_bin c2 (fun u v => u || v) w1 w2 hw1' hw2
  refine ⟨c3, w3, (e1.trans e2).trans e3, by omega, hw3, fun x => ?_⟩
  rw [ev3, e2.eval_mono x w1 hw1, ev1, ev2, e1.eval_mono x sel hs, e1.eval_mono x f hf]
  cases c.eval x sel <;> simp

private lemma mk_fin_array {ℓ m Δ : ℕ} {α : Type} (c_base : BCirc ℓ)
    (P : BCirc ℓ → Fin m → α → Prop)
    (hmono : ∀ {c₁ c₂ : BCirc ℓ} (i : Fin m) (a : α), c₁.Ext c₂ → P c₁ i a → P c₂ i a)
    (hstep : ∀ (i : Fin m) (c0 : BCirc ℓ), c_base.Ext c0 →
      ∃ (c' : BCirc ℓ) (a : α), c0.Ext c' ∧ c'.len ≤ c0.len + Δ ∧ P c' i a) :
    ∃ (c' : BCirc ℓ) (f : Fin m → α), c_base.Ext c' ∧ c'.len ≤ c_base.len + m * Δ ∧
      ∀ i : Fin m, P c' i (f i) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (c' : BCirc ℓ) (f : Fin k → α), c_base.Ext c' ∧ c'.len ≤ c_base.len + k * Δ ∧
        ∀ i : Fin k, P c' ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (f i) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨c_base, Fin.elim0, BCirc.Ext.refl c_base, by simp, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨c1, f1, e1, l1, hp1⟩ := ih (by omega)
      obtain ⟨c2, alast, e2, l2, hplast⟩ := hstep ⟨k, hk⟩ c1 e1
      refine ⟨c2, Fin.snoc f1 alast, e1.trans e2, ?_, fun i => ?_⟩
      · have : (k + 1) * Δ = k * Δ + Δ := by ring
        omega
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last, Fin.val_last] using hplast
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hmono ⟨j.1, by omega⟩ (f1 j) e2 (hp1 j)
  obtain ⟨c', f, e, l, hp⟩ := hgen m le_rfl
  exact ⟨c', f, e, l, fun i => by simpa using hp i⟩

private lemma mk_fold {ℓ n : ℕ} (c : BCirc ℓ) (op : Bool → Bool → Bool) (init : Bool)
    (ws : Fin n → ℕ) (hws : ∀ i : Fin n, ws i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (n + 1) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = Fin.foldl n (fun acc i => op acc (c.eval x (ws i))) init := by
  induction n with
  | zero =>
    obtain ⟨c', w, e, l, hw, ev⟩ := mk_const c init
    exact ⟨c', w, e, by omega, hw, fun x => by simp [ev]⟩
  | succ n ih =>
    obtain ⟨c1, w1, e1, l1, hw1, ev1⟩ :=
      ih (fun i => ws i.castSucc) (fun i => hws i.castSucc)
    have hlast : ws (Fin.last n) < ℓ + 1 + c1.len :=
      lt_of_lt_of_le (hws (Fin.last n)) (by have := e1.le_len; omega)
    obtain ⟨c2, w2, e2, l2, hw2, ev2⟩ := mk_bin c1 op w1 (ws (Fin.last n)) hw1 hlast
    refine ⟨c2, w2, e1.trans e2, by omega, hw2, fun x => ?_⟩
    rw [Fin.foldl_succ_last, ev2, ev1, e1.eval_mono x (ws (Fin.last n)) (hws (Fin.last n))]

private lemma foldl_and_eq_decide {n : ℕ} (f : Fin n → Bool) :
    Fin.foldl n (fun acc i => acc && f i) true = decide (∀ i : Fin n, f i = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih (fun i => f i.castSucc)]
    by_cases h1 : ∀ i : Fin n, f i.castSucc = true <;> cases h2 : f (Fin.last n)
    · rw [decide_eq_true h1, Bool.true_and]
      exact (decide_eq_false (fun hall => by have := hall (Fin.last n); simp [h2] at this)).symm
    · rw [decide_eq_true h1, Bool.true_and]
      exact (decide_eq_true (fun i => Fin.lastCases h2 (fun j => h1 j) i)).symm
    · rw [decide_eq_false h1, Bool.false_and]
      exact (decide_eq_false (fun hall => h1 fun j => hall j.castSucc)).symm
    · rw [decide_eq_false h1, Bool.false_and]
      exact (decide_eq_false (fun hall => h1 fun j => hall j.castSucc)).symm

private lemma foldl_or_eq_decide {n : ℕ} (f : Fin n → Bool) :
    Fin.foldl n (fun acc i => acc || f i) false = decide (∃ i : Fin n, f i = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih (fun i => f i.castSucc)]
    by_cases h1 : ∃ i : Fin n, f i.castSucc = true <;> cases h2 : f (Fin.last n)
    · simp only [h1, decide_true, Bool.true_or]
      rcases h1 with ⟨j, hj⟩; exact (decide_eq_true ⟨j.castSucc, hj⟩).symm
    · simp only [h1, decide_true, Bool.true_or]
      exact (decide_eq_true ⟨Fin.last n, h2⟩).symm
    · simp only [h1, decide_false, Bool.false_or]
      refine (decide_eq_false ?_).symm
      rintro ⟨i, hi⟩
      refine Fin.lastCases (fun h => by simp [h2] at h) (fun j hj => h1 ⟨j, hj⟩) i hi
    · simp only [h1, decide_false, Bool.false_or]
      exact (decide_eq_true ⟨Fin.last n, h2⟩).symm

private lemma mk_andFold {ℓ n : ℕ} (c : BCirc ℓ) (ws : Fin n → ℕ)
    (hws : ∀ i : Fin n, ws i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (n + 1) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (∀ i : Fin n, c.eval x (ws i) = true) := by
  obtain ⟨c', w, e, l, hw, ev⟩ := mk_fold c (· && ·) true ws hws
  exact ⟨c', w, e, l, hw, fun x => (ev x).trans (foldl_and_eq_decide _)⟩

private lemma mk_orFold {ℓ n : ℕ} (c : BCirc ℓ) (ws : Fin n → ℕ)
    (hws : ∀ i : Fin n, ws i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (n + 1) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (∃ i : Fin n, c.eval x (ws i) = true) := by
  obtain ⟨c', w, e, l, hw, ev⟩ := mk_fold c (· || ·) false ws hws
  exact ⟨c', w, e, l, hw, fun x => (ev x).trans (foldl_or_eq_decide _)⟩

private lemma mk_constVec {ℓ n : ℕ} (c : BCirc ℓ) (val : ℕ) :
    ∃ (c' : BCirc ℓ) (ws : Fin n → ℕ), c.Ext c' ∧ c'.len ≤ c.len + 1 ∧
      (∀ i : Fin n, ws i < ℓ + 1 + c'.len) ∧
      ∀ x (i : Fin n), c'.eval x (ws i) = Nat.testBit val i.1 := by
  obtain ⟨c', wT, e, l, hwT, evT⟩ := mk_const c true
  refine ⟨c', fun i => if Nat.testBit val i.1 then wT else ℓ, e, l, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> omega
  · intro x i
    dsimp only
    split_ifs with h
    · rw [evT, h]
    · have h0 : c'.eval x ℓ = false := by
        have e0 : (BCirc.empty ℓ).Ext c' := ⟨c'.gates, by simp [BCirc.empty]⟩
        rw [e0.eval_mono x ℓ (by simp [BCirc.empty, BCirc.len]), BCirc.empty_eval_false]
      rw [h0]; exact (Bool.eq_false_iff.mpr h).symm

private lemma mk_eqVec {ℓ n : ℕ} (c : BCirc ℓ) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (hb : ∀ i : Fin n, b i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (2 * n + 1) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (∀ i : Fin n, c.eval x (a i) = c.eval x (b i)) := by
  obtain ⟨c1, eqW, e1, l1, heq⟩ :=
    mk_fin_array (Δ := 1) c
      (P := fun c' i w => w < ℓ + 1 + c'.len ∧ ∀ x, c'.eval x w = (c.eval x (a i) == c.eval x (b i)))
      (fun i w he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega),
        fun x => (he.eval_mono x w hw).trans (ev x)⟩)
      (fun i c0 he0 => by
        have ha0 : a i < ℓ + 1 + c0.len := lt_of_lt_of_le (ha i) (by have := he0.le_len; omega)
        have hb0 : b i < ℓ + 1 + c0.len := lt_of_lt_of_le (hb i) (by have := he0.le_len; omega)
        obtain ⟨c', w, e', l', hw, ev⟩ := mk_bin c0 (fun u v => u == v) (a i) (b i) ha0 hb0
        exact ⟨c', w, e', l', hw, fun x => by
          rw [ev, he0.eval_mono x (a i) (ha i), he0.eval_mono x (b i) (hb i)]⟩)
  obtain ⟨c2, wOut, e2, l2, hwOut, evOut⟩ := mk_andFold c1 eqW (fun i => (heq i).1)
  refine ⟨c2, wOut, e1.trans e2, by omega, hwOut, fun x => ?_⟩
  rw [evOut]
  refine decide_eq_decide.mpr ?_
  constructor
  · intro hall i; have hi := hall i; rw [(heq i).2] at hi; exact beq_iff_eq.mp hi
  · intro hall i; rw [(heq i).2, hall i]; simp

private lemma bitsToNat_eq_iff {n : ℕ} (a b : Fin n → Bool) :
    bitsToNat a = bitsToNat b ↔ ∀ i : Fin n, a i = b i := by
  constructor
  · intro h
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      unfold bitsToNat at h
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
      have ha_lt : (∑ i : Fin n, if a i.castSucc = true then 2 ^ i.1 else 0) < 2 ^ n :=
        bitsToNat_lt (fun i : Fin n => a i.castSucc)
      have hb_lt : (∑ i : Fin n, if b i.castSucc = true then 2 ^ i.1 else 0) < 2 ^ n :=
        bitsToNat_lt (fun i : Fin n => b i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last] at h
      have hlast : a (Fin.last n) = b (Fin.last n) := by
        cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp [ha, hb] at h ⊢ <;> omega
      have hlo : bitsToNat (fun i : Fin n => a i.castSucc) = bitsToNat (fun i : Fin n => b i.castSucc) := by
        unfold bitsToNat; dsimp only; rw [hlast] at h; omega
      intro i
      refine Fin.lastCases hlast (fun j => ih _ _ hlo j) i
  · intro h; congr 1; exact funext h

private lemma bitsToNat_testBit (n val : ℕ) (hval : val < 2 ^ n) :
    bitsToNat (fun i : Fin n => Nat.testBit val i.1) = val := by
  induction n generalizing val with
  | zero => simp [bitsToNat]; omega
  | succ n ih =>
    unfold bitsToNat; rw [Fin.sum_univ_castSucc]
    have hlo : (∑ i : Fin n, if val.testBit i.1 then 2 ^ i.1 else 0) = val % 2 ^ n := by
      have hmod : ∀ i : Fin n, val.testBit i.1 = (val % 2 ^ n).testBit i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow]; simp [i.2]
      simp_rw [hmod]
      exact ih (val % 2 ^ n) (Nat.mod_lt val (Nat.two_pow_pos n))
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hlo]
    have hdiv_lt : val / 2 ^ n < 2 := by
      rw [pow_succ] at hval; exact Nat.div_lt_of_lt_mul (by omega)
    have hdm := Nat.div_add_mod val (2 ^ n)
    have h01 : val / 2 ^ n = 0 ∨ val / 2 ^ n = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt)
    rcases h01 with h0 | h1
    · have htb : val.testBit n = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]
      rw [h0, mul_zero, zero_add] at hdm
      rw [htb]; simp; exact hdm
    · have htb : val.testBit n = true := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
      rw [h1, mul_one] at hdm
      rw [htb]; simp; omega

private lemma mk_eqConst {ℓ n : ℕ} (c : BCirc ℓ) (a : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (val : ℕ) (hval : val < 2 ^ n) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (2 * n + 2) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (bitsToNat (fun i : Fin n => c.eval x (a i)) = val) := by
  obtain ⟨c1, cv, e1, l1, hcv, evcv⟩ := mk_constVec (n := n) c val
  have ha1 : ∀ i : Fin n, a i < ℓ + 1 + c1.len := fun i =>
    lt_of_lt_of_le (ha i) (by have := e1.le_len; omega)
  obtain ⟨c2, w, e2, l2, hw, ev⟩ := mk_eqVec c1 a cv ha1 hcv
  refine ⟨c2, w, e1.trans e2, by omega, hw, fun x => ?_⟩
  rw [ev]
  refine decide_eq_decide.mpr ?_
  rw [← bitsToNat_testBit n val hval, bitsToNat_eq_iff]
  constructor
  · intro hall i; rw [← e1.eval_mono x (a i) (ha i), hall i, evcv]
  · intro hall i; rw [e1.eval_mono x (a i) (ha i), hall i, evcv]

private lemma mk_ltVec {ℓ n : ℕ} (c : BCirc ℓ) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (hb : ∀ i : Fin n, b i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (4 * n + 1) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (bitsToNat (fun i : Fin n => c.eval x (a i)) <
                                 bitsToNat (fun i : Fin n => c.eval x (b i))) := by
  induction n with
  | zero =>
    obtain ⟨c', w, e, l, hw, ev⟩ := mk_const c false
    exact ⟨c', w, e, by omega, hw, fun x => by simp [ev, bitsToNat]⟩
  | succ n ih =>
    obtain ⟨c1, wLo, e1, l1, hwLo, evLo⟩ :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => ha i.castSucc) (fun i => hb i.castSucc)
    have haL1 : a (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (ha (Fin.last n)) (by have := e1.le_len; omega)
    have hbL1 : b (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (hb (Fin.last n)) (by have := e1.le_len; omega)
    obtain ⟨c2, wLtM, e2, l2, hwLtM, evLtM⟩ := mk_bin c1 (fun u v => (!u) && v) (a (Fin.last n)) (b (Fin.last n)) haL1 hbL1
    have haL2 : a (Fin.last n) < ℓ + 1 + c2.len := lt_of_lt_of_le haL1 (by have := e2.le_len; omega)
    have hbL2 : b (Fin.last n) < ℓ + 1 + c2.len := lt_of_lt_of_le hbL1 (by have := e2.le_len; omega)
    obtain ⟨c3, wEqM, e3, l3, hwEqM, evEqM⟩ := mk_bin c2 (fun u v => u == v) (a (Fin.last n)) (b (Fin.last n)) haL2 hbL2
    have hwLo3 : wLo < ℓ + 1 + c3.len := lt_of_lt_of_le hwLo (by have := (e2.trans e3).le_len; omega)
    obtain ⟨c4, wEqLo, e4, l4, hwEqLo, evEqLo⟩ := mk_bin c3 (fun u v => u && v) wEqM wLo hwEqM hwLo3
    have hwLtM4 : wLtM < ℓ + 1 + c4.len := lt_of_lt_of_le hwLtM (by have := (e3.trans e4).le_len; omega)
    obtain ⟨c5, wRes, e5, l5, hwRes, evRes⟩ := mk_bin c4 (fun u v => u || v) wLtM wEqLo hwLtM4 hwEqLo
    refine ⟨c5, wRes, (((e1.trans e2).trans e3).trans e4).trans e5, by omega, hwRes, fun x => ?_⟩
    rw [evRes, (e3.trans e4).eval_mono x wLtM hwLtM, evLtM, evEqLo, evEqM,
        (e2.trans e3).eval_mono x wLo hwLo, evLo,
        e2.eval_mono x (a (Fin.last n)) haL1, e2.eval_mono x (b (Fin.last n)) hbL1,
        e1.eval_mono x (a (Fin.last n)) (ha (Fin.last n)),
        e1.eval_mono x (b (Fin.last n)) (hb (Fin.last n))]
    unfold bitsToNat; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set sA := ∑ i : Fin n, if c.eval x (a i.castSucc) = true then 2 ^ i.1 else 0
    set sB := ∑ i : Fin n, if c.eval x (b i.castSucc) = true then 2 ^ i.1 else 0
    have hloA : sA < 2 ^ n := bitsToNat_lt (fun i : Fin n => c.eval x (a i.castSucc))
    have hloB : sB < 2 ^ n := bitsToNat_lt (fun i : Fin n => c.eval x (b i.castSucc))
    cases c.eval x (a (Fin.last n)) <;> cases c.eval x (b (Fin.last n)) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ite_true, ite_false, add_zero]
    · exact (decide_eq_true (by omega)).symm
    · exact (decide_eq_false (by omega)).symm
    · exact decide_eq_decide.mpr (by omega)

private lemma mk_leVec {ℓ n : ℕ} (c : BCirc ℓ) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (hb : ∀ i : Fin n, b i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (w : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (4 * n + 2) ∧ w < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x w = decide (bitsToNat (fun i : Fin n => c.eval x (a i)) ≤
                                 bitsToNat (fun i : Fin n => c.eval x (b i))) := by
  obtain ⟨c1, wLt, e1, l1, hwLt, evLt⟩ := mk_ltVec c b a hb ha
  obtain ⟨c2, wLe, e2, l2, hwLe, evLe⟩ := mk_not c1 wLt hwLt
  refine ⟨c2, wLe, e1.trans e2, by omega, hwLe, fun x => ?_⟩
  rw [evLe, evLt]
  by_cases h : bitsToNat (fun i : Fin n => c.eval x (b i)) < bitsToNat (fun i : Fin n => c.eval x (a i))
  · simp only [h, decide_true, Bool.not_true]; exact (decide_eq_false (by omega)).symm
  · simp only [h, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm

private lemma mk_subVec {ℓ n : ℕ} (c : BCirc ℓ) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (hb : ∀ i : Fin n, b i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (d : Fin n → ℕ) (wBor : ℕ),
      c.Ext c' ∧ c'.len ≤ c.len + (5 * n + 1) ∧
      (∀ i : Fin n, d i < ℓ + 1 + c'.len) ∧ wBor < ℓ + 1 + c'.len ∧
      ∀ x,
        bitsToNat (fun i : Fin n => c.eval x (a i)) +
          (if c'.eval x wBor then 2 ^ n else 0) =
        bitsToNat (fun i : Fin n => c.eval x (b i)) +
          bitsToNat (fun i : Fin n => c'.eval x (d i)) := by
  induction n with
  | zero =>
    obtain ⟨c', wB, e, l, hwB, evB⟩ := mk_const c false
    exact ⟨c', Fin.elim0, wB, e, by omega, fun i => Fin.elim0 i, hwB, fun x => by simp [evB, bitsToNat]⟩
  | succ n ih =>
    obtain ⟨c1, dLo, wBLo, e1, l1, hdLo, hwBLo, evLo⟩ :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => ha i.castSucc) (fun i => hb i.castSucc)
    have haL1 : a (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (ha (Fin.last n)) (by have := e1.le_len; omega)
    have hbL1 : b (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (hb (Fin.last n)) (by have := e1.le_len; omega)
    obtain ⟨c2, wAB, e2, l2, hwAB, evAB⟩ := mk_bin c1 xor (a (Fin.last n)) (b (Fin.last n)) haL1 hbL1
    have hwBLo2 : wBLo < ℓ + 1 + c2.len := lt_of_lt_of_le hwBLo (by have := e2.le_len; omega)
    obtain ⟨c3, wD, e3, l3, hwD, evD⟩ := mk_bin c2 xor wAB wBLo hwAB hwBLo2
    have haL3 : a (Fin.last n) < ℓ + 1 + c3.len := lt_of_lt_of_le haL1 (by have := (e2.trans e3).le_len; omega)
    have hbL3 : b (Fin.last n) < ℓ + 1 + c3.len := lt_of_lt_of_le hbL1 (by have := (e2.trans e3).le_len; omega)
    obtain ⟨c4, wT1, e4, l4, hwT1, evT1⟩ := mk_bin c3 (fun u v => (!u) && v) (a (Fin.last n)) (b (Fin.last n)) haL3 hbL3
    have hwAB4 : wAB < ℓ + 1 + c4.len := lt_of_lt_of_le hwAB (by have := (e3.trans e4).le_len; omega)
    have hwBLo4 : wBLo < ℓ + 1 + c4.len := lt_of_lt_of_le hwBLo2 (by have := (e3.trans e4).le_len; omega)
    obtain ⟨c5, wT2, e5, l5, hwT2, evT2⟩ := mk_bin c4 (fun u v => (!u) && v) wAB wBLo hwAB4 hwBLo4
    have hwT1_5 : wT1 < ℓ + 1 + c5.len := lt_of_lt_of_le hwT1 (by have := e5.le_len; omega)
    obtain ⟨c6, wBHi, e6, l6, hwBHi, evBHi⟩ := mk_bin c5 (fun u v => u || v) wT1 wT2 hwT1_5 hwT2
    let e26 := (((e2.trans e3).trans e4).trans e5).trans e6
    let e36 := ((e3.trans e4).trans e5).trans e6
    let e46 := (e4.trans e5).trans e6
    let e56 := e5.trans e6
    refine ⟨c6, Fin.snoc dLo wD, wBHi, e1.trans e26, by omega, ?_, hwBHi, fun x => ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact lt_of_lt_of_le hwD (by have := e46.le_len; omega)
      · simp only [Fin.snoc_castSucc]; exact lt_of_lt_of_le (hdLo j) (by have := e26.le_len; omega)
    · have hstep_lo := evLo x
      unfold bitsToNat at hstep_lo ⊢
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      have hd_eq : (∑ i : Fin n, if c6.eval x (dLo i) = true then 2 ^ i.1 else 0) =
          ∑ i : Fin n, if c1.eval x (dLo i) = true then 2 ^ i.1 else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [e26.eval_mono x (dLo i) (hdLo i)]
      rw [hd_eq]
      have hD_val : c6.eval x wD = xor (xor (c.eval x (a (Fin.last n))) (c.eval x (b (Fin.last n)))) (c1.eval x wBLo) := by
        rw [e46.eval_mono x wD hwD, evD, evAB, e2.eval_mono x wBLo hwBLo,
            e1.eval_mono x (a (Fin.last n)) (ha _), e1.eval_mono x (b (Fin.last n)) (hb _)]
      have hB_val : c6.eval x wBHi =
          (((!(c.eval x (a (Fin.last n)))) && c.eval x (b (Fin.last n))) ||
           ((!(xor (c.eval x (a (Fin.last n))) (c.eval x (b (Fin.last n))))) && c1.eval x wBLo)) := by
        rw [evBHi, e5.eval_mono x wT1 hwT1, evT1, evT2,
            (e3.trans e4).eval_mono x wAB hwAB, evAB,
            (e2.trans e3).eval_mono x (a (Fin.last n)) haL1,
            (e2.trans e3).eval_mono x (b (Fin.last n)) hbL1,
            ((e2.trans e3).trans e4).eval_mono x wBLo hwBLo,
            e1.eval_mono x (a (Fin.last n)) (ha _), e1.eval_mono x (b (Fin.last n)) (hb _)]
      rw [hD_val, hB_val, pow_succ]
      cases c.eval x (a (Fin.last n)) <;> cases c.eval x (b (Fin.last n)) <;> cases hbl : c1.eval x wBLo <;>
        simp only [hbl, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
          Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.false_eq_true,
          ite_true, ite_false, add_zero] at hstep_lo ⊢ <;>
        omega

private lemma mk_muxVec {ℓ n : ℕ} (c : BCirc ℓ) (sel : ℕ) (t f : Fin n → ℕ)
    (hs : sel < ℓ + 1 + c.len)
    (ht : ∀ i : Fin n, t i < ℓ + 1 + c.len) (hf : ∀ i : Fin n, f i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (out : Fin n → ℕ), c.Ext c' ∧ c'.len ≤ c.len + 3 * n ∧
      (∀ i : Fin n, out i < ℓ + 1 + c'.len) ∧
      ∀ x (i : Fin n), c'.eval x (out i) = if c.eval x sel then c.eval x (t i) else c.eval x (f i) := by
  obtain ⟨c', out, e, l, hp⟩ :=
    mk_fin_array (Δ := 3) c
      (P := fun c' i w => w < ℓ + 1 + c'.len ∧
        ∀ x, c'.eval x w = if c.eval x sel then c.eval x (t i) else c.eval x (f i))
      (fun i w he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega),
        fun x => (he.eval_mono x w hw).trans (ev x)⟩)
      (fun i c0 he0 => by
        have hs0 : sel < ℓ + 1 + c0.len := lt_of_lt_of_le hs (by have := he0.le_len; omega)
        have ht0 : t i < ℓ + 1 + c0.len := lt_of_lt_of_le (ht i) (by have := he0.le_len; omega)
        have hf0 : f i < ℓ + 1 + c0.len := lt_of_lt_of_le (hf i) (by have := he0.le_len; omega)
        obtain ⟨c1, w, e1, l1, hw, ev⟩ := mk_mux c0 sel (t i) (f i) hs0 ht0 hf0
        exact ⟨c1, w, e1, l1, hw, fun x => by
          rw [ev, he0.eval_mono x sel hs, he0.eval_mono x (t i) (ht i), he0.eval_mono x (f i) (hf i)]⟩)
  exact ⟨c', out, e, by omega, fun i => (hp i).1, fun x i => (hp i).2 x⟩

private lemma mk_atMostTwo {ℓ n : ℕ} (c : BCirc ℓ) (ws : Fin n → ℕ)
    (hws : ∀ i : Fin n, ws i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (wOut : ℕ), c.Ext c' ∧ c'.len ≤ c.len + (6 * n + 4) ∧ wOut < ℓ + 1 + c'.len ∧
      ∀ x, c'.eval x wOut =
        decide ((Finset.univ.filter fun i : Fin n => c.eval x (ws i) = true).card ≤ 2) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (c' : BCirc ℓ) (s1 s2 s3 : ℕ),
        c.Ext c' ∧ c'.len ≤ c.len + (6 * k + 3) ∧
        s1 < ℓ + 1 + c'.len ∧ s2 < ℓ + 1 + c'.len ∧ s3 < ℓ + 1 + c'.len ∧
        ∀ x,
          let cnt := (Finset.univ.filter fun i : Fin k => c.eval x (ws ⟨i.1, lt_of_lt_of_le i.2 hk⟩) = true).card
          c'.eval x s1 = decide (1 ≤ cnt) ∧
          c'.eval x s2 = decide (2 ≤ cnt) ∧
          c'.eval x s3 = decide (3 ≤ cnt) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨c1, w0, e1, l1, hw0, ev0⟩ := mk_const c false
      exact ⟨c1, w0, w0, w0, e1, by omega, hw0, hw0, hw0, fun x => by simp [ev0]⟩
    | succ k ih =>
      intro hk
      obtain ⟨c1, s1, s2, s3, e1, l1, hs1, hs2, hs3, ev1⟩ := ih (by omega)
      let wk := ws ⟨k, hk⟩
      have hwk1 : wk < ℓ + 1 + c1.len := lt_of_lt_of_le (hws ⟨k, hk⟩) (by have := e1.le_len; omega)
      obtain ⟨c2, t3, e2, l2, ht3, evt3⟩ := mk_bin c1 (· && ·) s2 wk hs2 hwk1
      have hs3_2 : s3 < ℓ + 1 + c2.len := lt_of_lt_of_le hs3 (by have := e2.le_len; omega)
      obtain ⟨c3, s3', e3, l3, hs3', evs3'⟩ := mk_bin c2 (· || ·) s3 t3 hs3_2 ht3
      have hs1_3 : s1 < ℓ + 1 + c3.len := lt_of_lt_of_le hs1 (by have := (e2.trans e3).le_len; omega)
      have hwk3 : wk < ℓ + 1 + c3.len := lt_of_lt_of_le hwk1 (by have := (e2.trans e3).le_len; omega)
      obtain ⟨c4, t2, e4, l4, ht2, evt2⟩ := mk_bin c3 (· && ·) s1 wk hs1_3 hwk3
      have hs2_4 : s2 < ℓ + 1 + c4.len := lt_of_lt_of_le hs2 (by have := ((e2.trans e3).trans e4).le_len; omega)
      obtain ⟨c5, s2', e5, l5, hs2', evs2'⟩ := mk_bin c4 (· || ·) s2 t2 hs2_4 ht2
      have hs1_5 : s1 < ℓ + 1 + c5.len := lt_of_lt_of_le hs1_3 (by have := (e4.trans e5).le_len; omega)
      have hwk5 : wk < ℓ + 1 + c5.len := lt_of_lt_of_le hwk3 (by have := (e4.trans e5).le_len; omega)
      obtain ⟨c6, s1', e6, l6, hs1', evs1'⟩ := mk_bin c5 (· || ·) s1 wk hs1_5 hwk5
      have hs3'_6 : s3' < ℓ + 1 + c6.len := lt_of_lt_of_le hs3' (by have := ((e4.trans e5).trans e6).le_len; omega)
      have hs2'_6 : s2' < ℓ + 1 + c6.len := lt_of_lt_of_le hs2' (by have := e6.le_len; omega)
      refine ⟨c6, s1', s2', s3', ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6, by omega,
        hs1', hs2'_6, hs3'_6, fun x => ?_⟩
      have hcard :
          (Finset.univ.filter fun i : Fin (k + 1) => c.eval x (ws ⟨i.1, lt_of_lt_of_le i.2 hk⟩) = true).card =
          (Finset.univ.filter fun i : Fin k => c.eval x (ws ⟨i.1, by omega⟩) = true).card +
            (if c.eval x wk = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [wk]
      dsimp only
      rw [hcard]
      set cnt := (Finset.univ.filter fun i : Fin k => c.eval x (ws ⟨i.1, by omega⟩) = true).card
      obtain ⟨h1, h2, h3⟩ := ev1 x
      have ev_s1' : c6.eval x s1' = (decide (1 ≤ cnt) || c.eval x wk) := by
        rw [evs1', (((e2.trans e3).trans e4).trans e5).eval_mono x s1 hs1,
            ((((e1.trans e2).trans e3).trans e4).trans e5).eval_mono x wk (hws ⟨k, hk⟩), h1]
      have ev_s2' : c6.eval x s2' = (decide (2 ≤ cnt) || (decide (1 ≤ cnt) && c.eval x wk)) := by
        rw [e6.eval_mono x s2' hs2', evs2', ((e2.trans e3).trans e4).eval_mono x s2 hs2, evt2,
            (e2.trans e3).eval_mono x s1 hs1, ((e1.trans e2).trans e3).eval_mono x wk (hws ⟨k, hk⟩), h1, h2]
      have ev_s3' : c6.eval x s3' = (decide (3 ≤ cnt) || (decide (2 ≤ cnt) && c.eval x wk)) := by
        rw [((e4.trans e5).trans e6).eval_mono x s3' hs3', evs3', e2.eval_mono x s3 hs3, evt3,
            e1.eval_mono x wk (hws ⟨k, hk⟩), h2, h3]
      rw [ev_s1', ev_s2', ev_s3']
      cases c.eval x wk
      · simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false, add_zero]
        exact ⟨trivial, trivial, trivial⟩
      · simp only [Bool.and_true, Bool.or_true, ite_true]
        refine ⟨(decide_eq_true (by omega)).symm, ?_, ?_⟩
        · by_cases h1c : 1 ≤ cnt
          · simp only [h1c, decide_true, Bool.or_true]; exact (decide_eq_true (by omega)).symm
          · simp only [h1c, decide_false, Bool.or_false]
            have h2f : ¬ (2 ≤ cnt) := by omega
            have h2f' : ¬ (2 ≤ cnt + 1) := by omega
            simp [h2f, h2f']
        · by_cases h2c : 2 ≤ cnt
          · simp only [h2c, decide_true, Bool.or_true]; exact (decide_eq_true (by omega)).symm
          · simp only [h2c, decide_false, Bool.or_false]
            have h3f : ¬ (3 ≤ cnt) := by omega
            have h3f' : ¬ (3 ≤ cnt + 1) := by omega
            simp [h3f, h3f']
  obtain ⟨c1, _, _, s3, e1, l1, _, _, hs3, ev1⟩ := hstep n le_rfl
  obtain ⟨c2, wOut, e2, l2, hwOut, evOut⟩ := mk_not c1 s3 hs3
  refine ⟨c2, wOut, e1.trans e2, by omega, hwOut, fun x => ?_⟩
  rw [evOut, (ev1 x).2.2]
  by_cases h3 : 3 ≤ (Finset.univ.filter fun i : Fin n => c.eval x (ws i) = true).card
  · simp only [h3, decide_true, Bool.not_true]; exact (decide_eq_false (by omega)).symm
  · simp only [h3, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm

private lemma mk_inlineCirc {ℓ ℓ_sub g_sub : ℕ} (c : BCirc ℓ)
    (in1 in2 : Fin g_sub → ℕ)
    (hin1 : ∀ i : Fin g_sub, in1 i < ℓ_sub + 1 + i.1)
    (hin2 : ∀ i : Fin g_sub, in2 i < ℓ_sub + 1 + i.1)
    (gateFn : Fin g_sub → Bool → Bool → Bool)
    (inpW : Fin ℓ_sub → ℕ) (hinpW : ∀ j : Fin ℓ_sub, inpW j < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (wireMap : Fin (ℓ_sub + 1 + g_sub) → ℕ),
      c.Ext c' ∧ c'.len ≤ c.len + g_sub ∧
      (∀ j : Fin (ℓ_sub + 1 + g_sub), wireMap j < ℓ + 1 + c'.len) ∧
      ∀ (x : Fin ℓ → Bool) (j : Fin (ℓ_sub + 1 + g_sub)),
        c'.eval x (wireMap j) =
          Fin.foldl g_sub
            (fun wv i =>
              Function.update wv ⟨ℓ_sub + 1 + i.1, by omega⟩
                (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                          (wv ⟨in2 i, by have := hin2 i; omega⟩)))
            (fun j => if h : j.1 < ℓ_sub then c.eval x (inpW ⟨j.1, h⟩) else false) j := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ g_sub),
      ∃ (c' : BCirc ℓ) (wm : Fin (ℓ_sub + 1 + k) → ℕ),
        c.Ext c' ∧ c'.len ≤ c.len + k ∧
        (∀ j : Fin (ℓ_sub + 1 + k), wm j < ℓ + 1 + c'.len) ∧
        ∀ (x : Fin ℓ → Bool) (j : Fin (ℓ_sub + 1 + k)),
          c'.eval x (wm j) =
            Fin.foldl k
              (fun wv (i : Fin k) =>
                Function.update wv ⟨ℓ_sub + 1 + i.1, by omega⟩
                  (gateFn ⟨i.1, by omega⟩
                    (wv ⟨in1 ⟨i.1, by omega⟩, by have := hin1 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)
                    (wv ⟨in2 ⟨i.1, by omega⟩, by have := hin2 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)))
              (fun j => if h : j.1 < ℓ_sub then c.eval x (inpW ⟨j.1, h⟩) else false) j := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨c, fun j => if h : j.1 < ℓ_sub then inpW ⟨j.1, h⟩ else ℓ, BCirc.Ext.refl c, by simp,
        fun j => by dsimp only; split_ifs with h; exact hinpW _; omega, fun x j => ?_⟩
      simp only [Fin.foldl_zero]
      split_ifs with h
      · rfl
      · have e0 : (BCirc.empty ℓ).Ext c := ⟨c.gates, by simp [BCirc.empty]⟩
        rw [e0.eval_mono x ℓ (by simp [BCirc.empty, BCirc.len]), BCirc.empty_eval_false]
    | succ k ih =>
      intro hk
      obtain ⟨c1, wm1, e1, l1, hwm1, ev1⟩ := ih (by omega)
      let i1 : Fin (ℓ_sub + 1 + k) := ⟨in1 ⟨k, hk⟩, by have := hin1 ⟨k, hk⟩; dsimp only at this; omega⟩
      let i2 : Fin (ℓ_sub + 1 + k) := ⟨in2 ⟨k, hk⟩, by have := hin2 ⟨k, hk⟩; dsimp only at this; omega⟩
      obtain ⟨c2, wNew, e2, l2, hwNew, evNew⟩ :=
        mk_bin c1 (gateFn ⟨k, hk⟩) (wm1 i1) (wm1 i2) (hwm1 i1) (hwm1 i2)
      let wm2 : Fin (ℓ_sub + 1 + (k + 1)) → ℕ := fun j =>
        if h : j.1 < ℓ_sub + 1 + k then wm1 ⟨j.1, h⟩ else wNew
      refine ⟨c2, wm2, e1.trans e2, by omega, ?_, fun x j => ?_⟩
      · intro j; dsimp only [wm2]; split_ifs with h
        · exact lt_of_lt_of_le (hwm1 ⟨j.1, h⟩) (by have := e2.le_len; omega)
        · exact hwNew
      · rw [Fin.foldl_succ_last]
        have hlift : ∀ (r : ℕ) (hr : r ≤ k) (j' : Fin (ℓ_sub + 1 + (k + 1))) (hj' : j'.1 < ℓ_sub + 1 + k),
            Fin.foldl r
              (fun (wv : Fin (ℓ_sub + 1 + (k + 1)) → Bool) (i : Fin r) =>
                Function.update wv ⟨ℓ_sub + 1 + i.1, by omega⟩
                  (gateFn ⟨i.1, by omega⟩
                    (wv ⟨in1 ⟨i.1, by omega⟩, by have := hin1 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)
                    (wv ⟨in2 ⟨i.1, by omega⟩, by have := hin2 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)))
              (fun (j : Fin (ℓ_sub + 1 + (k + 1))) => if h : j.1 < ℓ_sub then c.eval x (inpW ⟨j.1, h⟩) else false) j' =
            Fin.foldl r
              (fun (wv : Fin (ℓ_sub + 1 + k) → Bool) (i : Fin r) =>
                Function.update wv ⟨ℓ_sub + 1 + i.1, by omega⟩
                  (gateFn ⟨i.1, by omega⟩
                    (wv ⟨in1 ⟨i.1, by omega⟩, by have := hin1 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)
                    (wv ⟨in2 ⟨i.1, by omega⟩, by have := hin2 ⟨i.1, by omega⟩; dsimp only at this; omega⟩)))
              (fun (j : Fin (ℓ_sub + 1 + k)) => if h : j.1 < ℓ_sub then c.eval x (inpW ⟨j.1, h⟩) else false) ⟨j'.1, hj'⟩ := by
          intro r
          induction r with
          | zero => intro _ _ _; simp
          | succ r ihr =>
            intro hr j' hj'
            rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
            simp only [Fin.val_last, Fin.val_castSucc]
            by_cases hje : j'.1 = ℓ_sub + 1 + r
            · have he1 : j' = ⟨ℓ_sub + 1 + r, by omega⟩ := Fin.ext hje
              have he2 : (⟨j'.1, hj'⟩ : Fin (ℓ_sub + 1 + k)) = ⟨ℓ_sub + 1 + r, by omega⟩ := Fin.ext hje
              rw [he2, Function.update_self, he1, Function.update_self]
              have h1 := hin1 ⟨r, by omega⟩; dsimp only at h1
              have h2 := hin2 ⟨r, by omega⟩; dsimp only at h2
              rw [ihr (by omega) ⟨in1 ⟨r, by omega⟩, by omega⟩ (by dsimp; omega),
                  ihr (by omega) ⟨in2 ⟨r, by omega⟩, by omega⟩ (by dsimp; omega)]
            · rw [Function.update_of_ne (fun h => hje (congrArg Fin.val h)),
                  Function.update_of_ne (fun h => hje (congrArg Fin.val h))]
              exact ihr (by omega) j' hj'
        simp only [Fin.val_last, Fin.val_castSucc]
        dsimp only [wm2]
        by_cases hjlt : j.1 < ℓ_sub + 1 + k
        · rw [dif_pos hjlt, Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
          rw [e2.eval_mono x (wm1 ⟨j.1, hjlt⟩) (hwm1 ⟨j.1, hjlt⟩), ev1 x ⟨j.1, hjlt⟩, ← hlift k le_rfl j hjlt]
        · have heq : j = ⟨ℓ_sub + 1 + k, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          rw [dif_neg hjlt, heq, Function.update_self]
          have h1 := hin1 ⟨k, hk⟩; dsimp only at h1
          have h2 := hin2 ⟨k, hk⟩; dsimp only at h2
          rw [evNew, ev1 x i1, ev1 x i2,
              ← hlift k le_rfl ⟨in1 ⟨k, hk⟩, by omega⟩ (by dsimp; omega),
              ← hlift k le_rfl ⟨in2 ⟨k, hk⟩, by omega⟩ (by dsimp; omega)]
  exact hprefix g_sub le_rfl

private lemma mk_selectBit {ℓ n k : ℕ} (c : BCirc ℓ)
    (bits : Fin n → ℕ) (hbits : ∀ i : Fin n, bits i < ℓ + 1 + c.len)
    (idx : Fin k → ℕ) (hidx : ∀ b : Fin k, idx b < ℓ + 1 + c.len) (hn : n ≤ 2 ^ k) :
    ∃ (c' : BCirc ℓ) (wOut : ℕ),
      c.Ext c' ∧ c'.len ≤ c.len + n * (2 * k + 5) + 1 ∧ wOut < ℓ + 1 + c'.len ∧
      ∀ x,
        let v := bitsToNat (fun b : Fin k => c.eval x (idx b))
        c'.eval x wOut = if hv : v < n then c.eval x (bits ⟨v, hv⟩) else false := by
  have hloop : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ (c' : BCirc ℓ) (wAcc : ℕ),
        c.Ext c' ∧ c'.len ≤ c.len + m * (2 * k + 5) + 1 ∧ wAcc < ℓ + 1 + c'.len ∧
        ∀ x,
          let v := bitsToNat (fun b : Fin k => c.eval x (idx b))
          c'.eval x wAcc = if hv : v < m then c.eval x (bits ⟨v, lt_of_lt_of_le hv hm⟩) else false := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨c1, w0, e1, l1, hw0, ev0⟩ := mk_const c false
      exact ⟨c1, w0, e1, by simp; omega, hw0, fun x => by simp [ev0]⟩
    | succ m ih =>
      intro hm
      obtain ⟨c1, wAcc, e1, l1, hwAcc, evAcc⟩ := ih (by omega)
      have hidx1 : ∀ b : Fin k, idx b < ℓ + 1 + c1.len := fun b =>
        lt_of_lt_of_le (hidx b) (by have := e1.le_len; omega)
      obtain ⟨c2, wEq, e2, l2, hwEq, evEq⟩ := mk_eqConst c1 idx hidx1 m (by omega)
      have hbm2 : bits ⟨m, hm⟩ < ℓ + 1 + c2.len :=
        lt_of_lt_of_le (hbits ⟨m, hm⟩) (by have := (e1.trans e2).le_len; omega)
      have hwAcc2 : wAcc < ℓ + 1 + c2.len := lt_of_lt_of_le hwAcc (by have := e2.le_len; omega)
      obtain ⟨c3, wNew, e3, l3, hwNew, evNew⟩ := mk_mux c2 wEq (bits ⟨m, hm⟩) wAcc hwEq hbm2 hwAcc2
      refine ⟨c3, wNew, (e1.trans e2).trans e3, ?_, hwNew, fun x => ?_⟩
      · have : (m + 1) * (2 * k + 5) = m * (2 * k + 5) + (2 * k + 5) := by ring
        omega
      · dsimp only
        rw [evNew, evEq, (e1.trans e2).eval_mono x (bits ⟨m, hm⟩) (hbits ⟨m, hm⟩),
            e2.eval_mono x wAcc hwAcc, evAcc]
        have hidx_eq : bitsToNat (fun b : Fin k => c1.eval x (idx b)) =
            bitsToNat (fun b : Fin k => c.eval x (idx b)) := by
          congr 1; funext b; exact e1.eval_mono x (idx b) (hidx b)
        rw [hidx_eq]
        set v := bitsToNat (fun b : Fin k => c.eval x (idx b))
        by_cases hveq : v = m
        · subst hveq; simp
        · simp only [hveq, decide_false, Bool.false_eq_true, ite_false]
          by_cases hlt : v < m
          · have hlt' : v < m + 1 := by omega
            simp only [hlt, hlt', dite_true]
          · have hlt' : ¬ (v < m + 1) := by omega
            simp only [hlt, hlt', dite_false]
  exact hloop n le_rfl

private lemma mk_selectVec {ℓ m n : ℕ} (c : BCirc ℓ)
    (cond : Fin m → ℕ) (hcond : ∀ i : Fin m, cond i < ℓ + 1 + c.len)
    (vals : Fin m → Fin n → ℕ) (hvals : ∀ i j, vals i j < ℓ + 1 + c.len)
    (defVal : Fin n → ℕ) (hdef : ∀ j, defVal j < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (out : Fin n → ℕ),
      c.Ext c' ∧ c'.len ≤ c.len + m * (3 * n) ∧
      (∀ j : Fin n, out j < ℓ + 1 + c'.len) ∧
      ∀ x (j : Fin n),
        c'.eval x (out j) =
          Fin.foldl m (fun acc i => if c.eval x (cond i) then c.eval x (vals i j) else acc)
            (c.eval x (defVal j)) := by
  induction m with
  | zero =>
    exact ⟨c, defVal, BCirc.Ext.refl c, by simp, hdef, fun x j => by simp⟩
  | succ m ih =>
    obtain ⟨c1, acc, e1, l1, hacc, evAcc⟩ :=
      ih (fun i => cond i.castSucc) (fun i => hcond i.castSucc)
        (fun i => vals i.castSucc) (fun i j => hvals i.castSucc j)
    have hcl1 : cond (Fin.last m) < ℓ + 1 + c1.len :=
      lt_of_lt_of_le (hcond (Fin.last m)) (by have := e1.le_len; omega)
    have hvl1 : ∀ j, vals (Fin.last m) j < ℓ + 1 + c1.len := fun j =>
      lt_of_lt_of_le (hvals (Fin.last m) j) (by have := e1.le_len; omega)
    obtain ⟨c2, out, e2, l2, hout, evOut⟩ := mk_muxVec c1 (cond (Fin.last m)) (vals (Fin.last m)) acc hcl1 hvl1 hacc
    refine ⟨c2, out, e1.trans e2, ?_, hout, fun x j => ?_⟩
    · have : (m + 1) * (3 * n) = m * (3 * n) + 3 * n := by ring
      omega
    · rw [Fin.foldl_succ_last, evOut, e1.eval_mono x (cond (Fin.last m)) (hcond _),
          e1.eval_mono x (vals (Fin.last m) j) (hvals _ j), evAcc]

private lemma mk_addVec {ℓ n : ℕ} (c : BCirc ℓ) (a b : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i < ℓ + 1 + c.len) (hb : ∀ i : Fin n, b i < ℓ + 1 + c.len) :
    ∃ (c' : BCirc ℓ) (s : Fin n → ℕ) (wCar : ℕ),
      c.Ext c' ∧ c'.len ≤ c.len + (5 * n + 1) ∧
      (∀ i : Fin n, s i < ℓ + 1 + c'.len) ∧ wCar < ℓ + 1 + c'.len ∧
      ∀ x,
        bitsToNat (fun i : Fin n => c.eval x (a i)) +
          bitsToNat (fun i : Fin n => c.eval x (b i)) =
        bitsToNat (fun i : Fin n => c'.eval x (s i)) +
          (if c'.eval x wCar then 2 ^ n else 0) := by
  induction n with
  | zero =>
    obtain ⟨c', wC, e, l, hwC, evC⟩ := mk_const c false
    exact ⟨c', Fin.elim0, wC, e, by omega, fun i => Fin.elim0 i, hwC, fun x => by simp [evC, bitsToNat]⟩
  | succ n ih =>
    obtain ⟨c1, sLo, wCLo, e1, l1, hsLo, hwCLo, evLo⟩ :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => ha i.castSucc) (fun i => hb i.castSucc)
    have haL1 : a (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (ha (Fin.last n)) (by have := e1.le_len; omega)
    have hbL1 : b (Fin.last n) < ℓ + 1 + c1.len := lt_of_lt_of_le (hb (Fin.last n)) (by have := e1.le_len; omega)
    obtain ⟨c2, wAB, e2, l2, hwAB, evAB⟩ := mk_bin c1 xor (a (Fin.last n)) (b (Fin.last n)) haL1 hbL1
    have hwCLo2 : wCLo < ℓ + 1 + c2.len := lt_of_lt_of_le hwCLo (by have := e2.le_len; omega)
    obtain ⟨c3, wS, e3, l3, hwS, evS⟩ := mk_bin c2 xor wAB wCLo hwAB hwCLo2
    have haL3 : a (Fin.last n) < ℓ + 1 + c3.len := lt_of_lt_of_le haL1 (by have := (e2.trans e3).le_len; omega)
    have hbL3 : b (Fin.last n) < ℓ + 1 + c3.len := lt_of_lt_of_le hbL1 (by have := (e2.trans e3).le_len; omega)
    obtain ⟨c4, wT1, e4, l4, hwT1, evT1⟩ := mk_bin c3 (· && ·) (a (Fin.last n)) (b (Fin.last n)) haL3 hbL3
    have hwAB4 : wAB < ℓ + 1 + c4.len := lt_of_lt_of_le hwAB (by have := (e3.trans e4).le_len; omega)
    have hwCLo4 : wCLo < ℓ + 1 + c4.len := lt_of_lt_of_le hwCLo2 (by have := (e3.trans e4).le_len; omega)
    obtain ⟨c5, wT2, e5, l5, hwT2, evT2⟩ := mk_bin c4 (· && ·) wAB wCLo hwAB4 hwCLo4
    have hwT1_5 : wT1 < ℓ + 1 + c5.len := lt_of_lt_of_le hwT1 (by have := e5.le_len; omega)
    obtain ⟨c6, wCHi, e6, l6, hwCHi, evCHi⟩ := mk_bin c5 (· || ·) wT1 wT2 hwT1_5 hwT2
    let e26 := (((e2.trans e3).trans e4).trans e5).trans e6
    let e46 := (e4.trans e5).trans e6
    refine ⟨c6, Fin.snoc sLo wS, wCHi, e1.trans e26, by omega, ?_, hwCHi, fun x => ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact lt_of_lt_of_le hwS (by have := e46.le_len; omega)
      · simp only [Fin.snoc_castSucc]; exact lt_of_lt_of_le (hsLo j) (by have := e26.le_len; omega)
    · have hstep_lo := evLo x
      unfold bitsToNat at hstep_lo ⊢
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      have hs_eq : (∑ i : Fin n, if c6.eval x (sLo i) = true then 2 ^ i.1 else 0) =
          ∑ i : Fin n, if c1.eval x (sLo i) = true then 2 ^ i.1 else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [e26.eval_mono x (sLo i) (hsLo i)]
      rw [hs_eq]
      have hS_val : c6.eval x wS = xor (xor (c.eval x (a (Fin.last n))) (c.eval x (b (Fin.last n)))) (c1.eval x wCLo) := by
        rw [e46.eval_mono x wS hwS, evS, evAB, e2.eval_mono x wCLo hwCLo,
            e1.eval_mono x (a (Fin.last n)) (ha _), e1.eval_mono x (b (Fin.last n)) (hb _)]
      have hC_val : c6.eval x wCHi =
          ((c.eval x (a (Fin.last n)) && c.eval x (b (Fin.last n))) ||
           ((xor (c.eval x (a (Fin.last n))) (c.eval x (b (Fin.last n)))) && c1.eval x wCLo)) := by
        rw [evCHi, e5.eval_mono x wT1 hwT1, evT1, evT2,
            (e3.trans e4).eval_mono x wAB hwAB, evAB,
            (e2.trans e3).eval_mono x (a (Fin.last n)) haL1,
            (e2.trans e3).eval_mono x (b (Fin.last n)) hbL1,
            ((e2.trans e3).trans e4).eval_mono x wCLo hwCLo,
            e1.eval_mono x (a (Fin.last n)) (ha _), e1.eval_mono x (b (Fin.last n)) (hb _)]
      rw [hS_val, hC_val, pow_succ]
      cases c.eval x (a (Fin.last n)) <;> cases c.eval x (b (Fin.last n)) <;> cases hcl : c1.eval x wCLo <;>
        simp only [hcl, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.true_and, Bool.false_and,
          Bool.true_or, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, add_zero] at hstep_lo ⊢ <;>
        omega

private lemma bitsToNat_resize {m n : ℕ} (f : Fin m → Bool) (h : bitsToNat f < 2 ^ n) :
    bitsToNat (fun i : Fin n => if hi : i.1 < m then f ⟨i.1, hi⟩ else false) = bitsToNat f := by
  have hzero : ∀ i : Fin m, n ≤ i.1 → f i = false := by
    intro i hi
    by_contra hf
    have htrue : f i = true := by cases hv : f i <;> simp_all
    have hle : 2 ^ i.1 ≤ bitsToNat f := by
      unfold bitsToNat
      calc 2 ^ i.1 = (if f i = true then 2 ^ i.1 else 0) := by simp [htrue]
        _ ≤ ∑ j : Fin m, if f j = true then 2 ^ j.1 else 0 :=
            Finset.single_le_sum (f := fun j : Fin m => if f j = true then 2 ^ j.1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hpow : 2 ^ n ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by norm_num) hi
    omega
  unfold bitsToNat
  let g : ℕ → ℕ := fun i => if hi : i < m then (if f ⟨i, hi⟩ = true then 2 ^ i else 0) else 0
  have h1 : (∑ i : Fin n, if (if hi : i.1 < m then f ⟨i.1, hi⟩ else false) = true then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range (min n m), g i := by
    calc (∑ i : Fin n, if (if hi : i.1 < m then f ⟨i.1, hi⟩ else false) = true then 2 ^ i.1 else 0)
        = ∑ i : Fin n, g i.1 := Finset.sum_congr rfl fun i _ => by
            dsimp only [g]; split_ifs <;> simp_all
      _ = ∑ i ∈ Finset.range n, g i := Fin.sum_univ_eq_sum_range g n
      _ = ∑ i ∈ Finset.range (min n m), g i := by
            symm; refine Finset.sum_subset (Finset.range_mono (min_le_left n m)) fun i hi hnot => ?_
            simp only [Finset.mem_range] at hi hnot
            dsimp only [g]; rw [dif_neg (by omega)]
  have h2 : (∑ i : Fin m, if f i = true then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range (min n m), g i := by
    calc (∑ i : Fin m, if f i = true then 2 ^ i.1 else 0)
        = ∑ i : Fin m, g i.1 := Finset.sum_congr rfl fun i _ => by
            dsimp only [g]; rw [dif_pos i.2]
      _ = ∑ i ∈ Finset.range m, g i := Fin.sum_univ_eq_sum_range g m
      _ = ∑ i ∈ Finset.range (min n m), g i := by
            symm; refine Finset.sum_subset (Finset.range_mono (min_le_right n m)) fun i hi hnot => ?_
            simp only [Finset.mem_range] at hi hnot
            dsimp only [g]; rw [dif_pos hi, hzero ⟨i, hi⟩ (by dsimp; omega)]; simp
  rw [h1, h2]

private lemma mul_add_inj {a b c d M : ℕ} (hb : b < M) (hd : d < M)
    (h : a * M + b = c * M + d) : a = c ∧ b = d := by
  have hM : 0 < M := by omega
  have h' : M * a + b = M * c + d := by rw [mul_comm M a, mul_comm M c]; exact h
  have hdiv : (M * a + b) / M = (M * c + d) / M := congrArg (· / M) h'
  have hmod : (M * a + b) % M = (M * c + d) % M := congrArg (· % M) h'
  rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hb, add_zero,
      Nat.mul_add_div hM, Nat.div_eq_of_lt hd, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at hmod
  exact ⟨hdiv, hmod⟩

/-! ## Section 2: Packetized Closed Trivalent Network (`CECtx` and `cellEvalNet`) -/

private structure CECtx (p : ℕ) [Fact (Nat.Prime p)] where
  w : ℕ
  ℓ : ℕ
  s_exp : ℕ
  ν : ℕ
  R : ℕ
  hw : 4 ≤ w
  hℓ : 10 * w ≤ ℓ
  hsν : s_exp < ν
  hR1 : 1 ≤ R
  hRw : R ≤ 2 ^ w
  hμw : ν - s_exp ≤ w
  hSw : 2 ^ s_exp < 2 ^ w
  H : ℕ
  numEdges : ℕ
  u : ℕ
  hH_pos : 1 ≤ H
  localDeg : Fin H → ℕ
  localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool
  tableOf : (ℕ → BitVec w) → ∀ v : Fin H, (Fin (ν - s_exp) → Bool) → (Fin (localDeg v) → Bool) → ZMod p
  hdeg_le : ∀ v : Fin H, localDeg v ≤ 3 * u
  hlocalPort_inj : ∀ v : Fin H, Function.Injective (localPort v)
  hHw : H < 2 ^ w
  hEw : numEdges < 2 ^ w
  huw : u < 2 ^ w
  -- Root template
  numPos0 : ℕ
  nV_r : ℕ
  nE_r : ℕ
  deg_r : Fin nV_r → ℕ
  wire_r : ∀ i : Fin nV_r, Fin (deg_r i) → Fin nE_r ⊕ Fin (localDeg ⟨0, hH_pos⟩)
  hdeg_r : ∀ i : Fin nV_r, deg_r i ≤ 3
  hint_r : ∀ e : Fin nE_r,
    (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) => wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2
  hext_r : ∀ b : Fin (localDeg ⟨0, hH_pos⟩),
    (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) => wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1
  posOf : Fin nV_r → Fin numPos0
  rowOf : Fin nV_r → Fin (2 ^ s_exp)
  g_tab : ℕ
  in1 : Fin g_tab → ℕ
  in2 : Fin g_tab → ℕ
  hin1 : ∀ i : Fin g_tab, in1 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1
  hin2 : ∀ i : Fin g_tab, in2 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1
  gateFn : Fin g_tab → Bool → Bool → Bool
  tabOut : Fin ((Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + g_tab)
  hRoot_eval :
    let nP := Nat.clog 2 (numPos0 + 1)
    let ℓ_tab := nP + ν + w + 3
    let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
      Fin.foldl g_tab
        (fun wv i =>
          Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
            (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                      (wv ⟨in2 i, by have := hin2 i; omega⟩)))
        (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
    ∀ (D : ℕ → BitVec w) (x_hi : Fin (ν - s_exp) → Bool),
      let D_bkt : Fin (2 ^ s_exp) → BitVec w := fun r =>
        if bitsToNat x_hi * 2 ^ s_exp + r.1 < R then D (bitsToNat x_hi * 2 ^ s_exp + r.1) else 0
      let rootTab : ∀ i : Fin nV_r, (Fin (deg_r i) → Bool) → ZMod p := fun i a =>
        let inp : Fin ℓ_tab → Bool := fun j =>
          if _h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
          else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
          else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
          else if _h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
          else
            let q := j.1 - (nP + ν + w)
            if hq : q < deg_r i then a ⟨q, hq⟩ else false
        if circEval inp tabOut then (1 : ZMod p) else 0
      ({ numVerts := nV_r
         numIntEdges := nE_r
         deg := deg_r
         wire := wire_r
         int_deg_le_two := hint_r
         ext_deg_le_one := hext_r
         table := rootTab } : TensorNet (ZMod p) (localDeg ⟨0, hH_pos⟩)).eval =
        tableOf D ⟨0, hH_pos⟩ x_hi
  -- Non-root constant nets
  nonRootNet : ∀ (v : Fin H), v.1 ≠ 0 → TensorNet (ZMod p) (localDeg v)
  hNR_spec : ∀ v hv,
    (nonRootNet v hv).isTrivalent ∧
    (nonRootNet v hv).numVerts ≤ 2 * u ∧
    (nonRootNet v hv).numIntEdges = 0 ∧
    ∀ (D : ℕ → BitVec w) (x_hi : Fin (ν - s_exp) → Bool),
      (nonRootNet v hv).eval = tableOf D v x_hi
  -- Auxiliary nets
  numAuxTypes : ℕ
  M_auxV : ℕ
  M_auxE : ℕ
  M_auxArity : ℕ
  M_W : ℕ
  auxArity : Fin numAuxTypes → ℕ
  auxTable : (a : Fin numAuxTypes) → (Fin (auxArity a) → Bool) → ZMod p
  auxNet : ∀ a : Fin numAuxTypes, TensorNet (ZMod p) (auxArity a)
  hAuxNw : numAuxTypes < 2 ^ w
  hAuxAw : M_auxArity < 2 ^ w
  hMW1 : 1 ≤ M_W
  hMWw : M_W < 2 ^ w
  hAux_spec : ∀ a : Fin numAuxTypes,
    (auxNet a).isTrivalent ∧
    (auxNet a).eval = auxTable a ∧
    (auxNet a).numVerts ≤ M_auxV ∧
    (auxNet a).numIntEdges ≤ M_auxE ∧
    auxArity a ≤ M_auxArity

namespace CECtx

variable {p : ℕ} [Fact (Nat.Prime p)] (ctx : CECtx p)

private abbrev S : ℕ := 2 ^ ctx.s_exp
private abbrev μ : ℕ := ctx.ν - ctx.s_exp
private abbrev v0 : Fin ctx.H := ⟨0, ctx.hH_pos⟩
private abbrev N_pkt : ℕ := ctx.ℓ / (10 * ctx.w)
private abbrev M_V : ℕ := max ctx.nV_r (max (2 * ctx.u) ctx.M_auxV)
private abbrev M_E : ℕ := max ctx.nE_r ctx.M_auxE
private abbrev M_ext : ℕ := max (3 * ctx.u) ctx.M_auxArity
private abbrev V_tot : ℕ := ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E + ctx.M_W)
private abbrev E_tot : ℕ := ctx.N_pkt * (ctx.M_E + ctx.M_ext + ctx.M_W)
private abbrev eBits : ℕ := Nat.clog 2 (ctx.E_tot + 1)
private abbrev pBits : ℕ := (fun _ => Nat.log2 p + 1) ctx

private lemma N_pkt_pos : 1 ≤ ctx.N_pkt := by
  have h1 : 0 < 10 * ctx.w := by have := ctx.hw; omega
  exact Nat.div_pos ctx.hℓ h1

private lemma E_tot_pos : 1 ≤ ctx.E_tot := by
  have h1 := ctx.N_pkt_pos
  have h2 := ctx.hMW1
  exact Nat.mul_pos h1 (by omega)

private lemma eBits_le_E_tot : ctx.eBits ≤ ctx.E_tot := by
  have hpos := ctx.E_tot_pos
  have hpow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst h0; norm_num
      · have := ih (by omega); rw [pow_succ]; omega
  exact Nat.clog_le_of_le_pow (hpow ctx.E_tot hpos)

private lemma E_tot_lt_pow_eBits : ctx.E_tot < 2 ^ ctx.eBits := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (ctx.E_tot + 1)
  unfold eBits; omega

private lemma ePriv_lt (k : Fin ctx.N_pkt) (e : Fin ctx.M_E) :
    k.1 * ctx.M_E + e.1 < ctx.E_tot := by
  have h1 : k.1 * ctx.M_E + e.1 < ctx.N_pkt * ctx.M_E := by
    have : (k.1 + 1) * ctx.M_E ≤ ctx.N_pkt * ctx.M_E := Nat.mul_le_mul_right _ k.2
    rw [add_mul, one_mul] at this; omega
  have h2 : ctx.N_pkt * ctx.M_E ≤ ctx.E_tot := Nat.mul_le_mul_left _ (by omega)
  omega

private lemma ePin_lt (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    ctx.N_pkt * ctx.M_E + k.1 * ctx.M_ext + p'.1 < ctx.E_tot := by
  have h1 : k.1 * ctx.M_ext + p'.1 < ctx.N_pkt * ctx.M_ext := by
    have : (k.1 + 1) * ctx.M_ext ≤ ctx.N_pkt * ctx.M_ext := Nat.mul_le_mul_right _ k.2
    rw [add_mul, one_mul] at this; omega
  have h2 : ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_ext ≤ ctx.E_tot := by
    unfold E_tot; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

private lemma eBundle_lt (k₀ : Fin ctx.N_pkt) (off : Fin ctx.M_W) :
    ctx.N_pkt * (ctx.M_E + ctx.M_ext) + k₀.1 * ctx.M_W + off.1 < ctx.E_tot := by
  have h1 : k₀.1 * ctx.M_W + off.1 < ctx.N_pkt * ctx.M_W := by
    have : (k₀.1 + 1) * ctx.M_W ≤ ctx.N_pkt * ctx.M_W := Nat.mul_le_mul_right _ k₀.2
    rw [add_mul, one_mul] at this; omega
  have h2 : ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W = ctx.E_tot := by
    unfold E_tot; ring
  omega

private def ePriv (k : Fin ctx.N_pkt) (e : Fin ctx.M_E) : Fin ctx.E_tot :=
  ⟨k.1 * ctx.M_E + e.1, ctx.ePriv_lt k e⟩

private def ePin (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) : Fin ctx.E_tot :=
  ⟨ctx.N_pkt * ctx.M_E + k.1 * ctx.M_ext + p'.1, ctx.ePin_lt k p'⟩

private def eBundle (k₀ : Fin ctx.N_pkt) (off : Fin ctx.M_W) : Fin ctx.E_tot :=
  ⟨ctx.N_pkt * (ctx.M_E + ctx.M_ext) + k₀.1 * ctx.M_W + off.1, ctx.eBundle_lt k₀ off⟩

private lemma ePriv_lt_bound (k : Fin ctx.N_pkt) (e : Fin ctx.M_E) :
    (ctx.ePriv k e).1 < ctx.N_pkt * ctx.M_E := by
  dsimp [ePriv]
  have : (k.1 + 1) * ctx.M_E ≤ ctx.N_pkt * ctx.M_E := Nat.mul_le_mul_right _ k.2
  rw [add_mul, one_mul] at this; omega

private lemma ePin_bounds (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    ctx.N_pkt * ctx.M_E ≤ (ctx.ePin k p').1 ∧ (ctx.ePin k p').1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) := by
  dsimp [ePin]
  have h1 : (k.1 + 1) * ctx.M_ext ≤ ctx.N_pkt * ctx.M_ext := Nat.mul_le_mul_right _ k.2
  rw [add_mul, one_mul] at h1
  have h2 : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_ext := by ring
  omega

private lemma eBundle_ge_bound (k₀ : Fin ctx.N_pkt) (off : Fin ctx.M_W) :
    ctx.N_pkt * (ctx.M_E + ctx.M_ext) ≤ (ctx.eBundle k₀ off).1 := by
  dsimp [eBundle]; omega

private def pktWire (k : Fin ctx.N_pkt) (f : Fin 10) (b : Fin ctx.w) : Fin ctx.ℓ :=
  ⟨(10 * k.1 + f.1) * ctx.w + b.1, by
    have hmul : ctx.N_pkt * (10 * ctx.w) ≤ ctx.ℓ := Nat.div_mul_le_self ctx.ℓ (10 * ctx.w)
    have h1 : (10 * k.1 + f.1) * ctx.w + b.1 < (10 * k.1 + 10) * ctx.w := by
      have hf : f.1 + 1 ≤ 10 := f.2
      have : (10 * k.1 + f.1 + 1) * ctx.w ≤ (10 * k.1 + 10) * ctx.w := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; have := b.2; omega
    have h2 : (10 * k.1 + 10) * ctx.w ≤ ctx.N_pkt * (10 * ctx.w) := by
      have hk : k.1 + 1 ≤ ctx.N_pkt := k.2
      have hmul2 : (k.1 + 1) * (10 * ctx.w) ≤ ctx.N_pkt * (10 * ctx.w) := Nat.mul_le_mul_right _ hk
      have heq : (k.1 + 1) * (10 * ctx.w) = (10 * k.1 + 10) * ctx.w := by ring
      omega
    omega⟩

private def pktBit (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (f : Fin 10) (b : Fin ctx.w) : Bool :=
  x (ctx.pktWire k f b)

private def pktVal (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (f : Fin 10) : ℕ :=
  bitsToNat (fun b : Fin ctx.w => ctx.pktBit x k f b)

private lemma pktVal_lt (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (f : Fin 10) :
    ctx.pktVal x k f < 2 ^ ctx.w :=
  bitsToNat_lt _

private def validBit (x : Fin ctx.ℓ → Bool) : Bool :=
  decide (∀ k₁ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ →
    ctx.pktVal x k₁ 0 = ctx.pktVal x k₂ 0 →
    (ctx.pktVal x k₁ 0 = 1 ∨ ctx.pktVal x k₁ 0 = 3) →
    ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)) &&
  decide (∀ k₁ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ →
    ctx.pktVal x k₁ 0 = 6 → ctx.pktVal x k₂ 0 = 6 →
    ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)) &&
  decide (∀ k₀ : Fin ctx.N_pkt, ctx.pktVal x k₀ 0 = 6 →
    ctx.pktVal x k₀ 3 ≤ ctx.M_W ∧
    (Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
      ctx.pktVal x k_att 0 = 4 ∧
      ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
      ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2).card ≤ 2) &&
  decide (∀ k : Fin ctx.N_pkt,
    (ctx.pktVal x k 0 = 1 → ctx.pktVal x k 3 < ctx.H) ∧
    (ctx.pktVal x k 0 = 3 → ctx.pktVal x k 3 < ctx.numAuxTypes))

private def bundleOwner (x : Fin ctx.ℓ → Bool) (k_att : Fin ctx.N_pkt) :
    Bool × Fin ctx.N_pkt × ℕ :=
  Fin.foldl ctx.N_pkt
    (fun acc k₀ =>
      if ctx.pktVal x k₀ 0 = 6 ∧ ctx.pktVal x k₀ 1 = ctx.pktVal x k_att 1 ∧
         ctx.pktVal x k₀ 2 = ctx.pktVal x k_att 7
      then (true, k₀, ctx.pktVal x k₀ 3)
      else acc)
    (false, ⟨0, ctx.N_pkt_pos⟩, 0)

private lemma bundleOwner_spec (x : Fin ctx.ℓ → Bool) (k_att : Fin ctx.N_pkt) :
    let res := ctx.bundleOwner x k_att
    res.1 = true →
      ctx.pktVal x res.2.1 0 = 6 ∧
      ctx.pktVal x res.2.1 1 = ctx.pktVal x k_att 1 ∧
      ctx.pktVal x res.2.1 2 = ctx.pktVal x k_att 7 ∧
      res.2.2 = ctx.pktVal x res.2.1 3 := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      (Fin.foldl m
        (fun acc (k₀ : Fin m) =>
          let k₀' : Fin ctx.N_pkt := ⟨k₀.1, lt_of_lt_of_le k₀.2 hm⟩
          if ctx.pktVal x k₀' 0 = 6 ∧ ctx.pktVal x k₀' 1 = ctx.pktVal x k_att 1 ∧
             ctx.pktVal x k₀' 2 = ctx.pktVal x k_att 7
          then (true, k₀', ctx.pktVal x k₀' 3)
          else acc)
        (false, ⟨0, ctx.N_pkt_pos⟩, 0)).1 = true →
        let res := Fin.foldl m
          (fun acc (k₀ : Fin m) =>
            let k₀' : Fin ctx.N_pkt := ⟨k₀.1, lt_of_lt_of_le k₀.2 hm⟩
            if ctx.pktVal x k₀' 0 = 6 ∧ ctx.pktVal x k₀' 1 = ctx.pktVal x k_att 1 ∧
               ctx.pktVal x k₀' 2 = ctx.pktVal x k_att 7
            then (true, k₀', ctx.pktVal x k₀' 3)
            else acc)
          (false, ⟨0, ctx.N_pkt_pos⟩, 0)
        ctx.pktVal x res.2.1 0 = 6 ∧
        ctx.pktVal x res.2.1 1 = ctx.pktVal x k_att 1 ∧
        ctx.pktVal x res.2.1 2 = ctx.pktVal x k_att 7 ∧
        res.2.2 = ctx.pktVal x res.2.1 3 := by
    intro m
    induction m with
    | zero => intro _ h; simp at h
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last]
      dsimp only
      split_ifs with h
      · intro _; exact ⟨h.1, h.2.1, h.2.2, rfl⟩
      · exact ih (by omega)
  exact hgen ctx.N_pkt le_rfl

private lemma bundleOwner_eq_of_unique (x : Fin ctx.ℓ → Bool) (k_att k₀ : Fin ctx.N_pkt)
    (hk₀ : ctx.pktVal x k₀ 0 = 6 ∧ ctx.pktVal x k₀ 1 = ctx.pktVal x k_att 1 ∧
           ctx.pktVal x k₀ 2 = ctx.pktVal x k_att 7)
    (huniq : ∀ k₁ : Fin ctx.N_pkt,
      ctx.pktVal x k₁ 0 = 6 → ctx.pktVal x k₁ 1 = ctx.pktVal x k_att 1 →
      ctx.pktVal x k₁ 2 = ctx.pktVal x k_att 7 → k₁ = k₀) :
    ctx.bundleOwner x k_att = (true, k₀, ctx.pktVal x k₀ 3) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      k₀.1 < m →
      Fin.foldl m
        (fun acc (k : Fin m) =>
          let k' : Fin ctx.N_pkt := ⟨k.1, lt_of_lt_of_le k.2 hm⟩
          if ctx.pktVal x k' 0 = 6 ∧ ctx.pktVal x k' 1 = ctx.pktVal x k_att 1 ∧
             ctx.pktVal x k' 2 = ctx.pktVal x k_att 7
          then (true, k', ctx.pktVal x k' 3)
          else acc)
        (false, ⟨0, ctx.N_pkt_pos⟩, 0) = (true, k₀, ctx.pktVal x k₀ 3) := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hm hlt
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      by_cases heq : k₀.1 = m
      · have hkf : (⟨m, hm⟩ : Fin ctx.N_pkt) = k₀ := Fin.ext heq.symm
        rw [hkf, if_pos hk₀]
      · have hne : (⟨m, hm⟩ : Fin ctx.N_pkt) ≠ k₀ := fun h => heq (congrArg Fin.val h).symm
        have hnot : ¬ (ctx.pktVal x ⟨m, hm⟩ 0 = 6 ∧ ctx.pktVal x ⟨m, hm⟩ 1 = ctx.pktVal x k_att 1 ∧
                       ctx.pktVal x ⟨m, hm⟩ 2 = ctx.pktVal x k_att 7) :=
          fun h => hne (huniq ⟨m, hm⟩ h.1 h.2.1 h.2.2)
        rw [if_neg hnot]
        exact ih (by omega) (by omega)
  exact hgen ctx.N_pkt le_rfl k₀.2

private def portDesc (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) : ℕ × ℕ × ℕ :=
  if _h1 : ctx.pktVal x k 0 = 1 then
    if hv : ctx.pktVal x k 3 < ctx.H then
      let v : Fin ctx.H := ⟨ctx.pktVal x k 3, hv⟩
      if hp : p'.1 < ctx.localDeg v then
        let info := ctx.localPort v ⟨p'.1, hp⟩
        (info.1.1, info.2.1.1, if info.2.2 then 1 else 0)
      else (0, 0, 0)
    else (0, 0, 0)
  else if ctx.pktVal x k 0 = 3 then
    (0, p'.1, 0)
  else (0, 0, 0)

private def matchInt (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext)
    (k_att : Fin ctx.N_pkt) : Bool :=
  let own := ctx.bundleOwner x k_att
  let pd := ctx.portDesc x k p'
  decide (
    ctx.pktVal x k_att 0 = 4 ∧
    own.1 = true ∧
    ctx.pktVal x k_att 1 = ctx.pktVal x k 1 ∧
    ((ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k_att 2 = 0 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 ∧
      ctx.pktVal x k_att 4 = pd.1 ∧ ctx.pktVal x k_att 5 = pd.2.2) ∨
     (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k_att 2 = 1 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2)) ∧
    ctx.pktVal x k_att 6 ≤ pd.2.1 ∧
    pd.2.1 - ctx.pktVal x k_att 6 < own.2.2)

private def matchOut (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext)
    (k_att : Fin ctx.N_pkt) : Bool :=
  let pd := ctx.portDesc x k p'
  decide (
    ctx.pktVal x k_att 0 = 5 ∧
    ctx.pktVal x k_att 1 = ctx.pktVal x k 1 ∧
    ((ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k_att 2 = 0 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 ∧
      ctx.pktVal x k_att 4 = pd.1 ∧ ctx.pktVal x k_att 5 = pd.2.2) ∨
     (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k_att 2 = 1 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2)) ∧
    ctx.pktVal x k_att 6 ≤ pd.2.1 ∧
    pd.2.1 - ctx.pktVal x k_att 6 < ctx.pktVal x k_att 7 ∧
    pd.2.1 - ctx.pktVal x k_att 6 < ctx.w)

private def portRoute (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    Bool × Bool × Fin ctx.N_pkt × ℕ × Bool :=
  let pd := ctx.portDesc x k p'
  Fin.foldl ctx.N_pkt
    (fun acc k_att =>
      if ctx.matchInt x k p' k_att then
        let own := ctx.bundleOwner x k_att
        let off := pd.2.1 - ctx.pktVal x k_att 6
        (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
      else if ctx.matchOut x k p' k_att then
        let off := pd.2.1 - ctx.pktVal x k_att 6
        let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
        (false, true, k_att, (ctx.ePin k p').1, zb)
      else acc)
    (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)

private lemma portRoute_spec (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    let r := ctx.portRoute x k p'
    (r.1 = false → r.2.2.2.1 = (ctx.ePin k p').1) ∧
    (r.1 = true →
      ctx.matchInt x k p' r.2.2.1 = true ∧
      r.2.1 = false ∧
      let own := ctx.bundleOwner x r.2.2.1
      let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x r.2.2.1 6
      r.2.2.2.1 = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      ((Fin.foldl m
        (fun acc (i : Fin m) =>
          let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          if ctx.matchInt x k p' k_att then
            let own := ctx.bundleOwner x k_att
            let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
            (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
          else if ctx.matchOut x k p' k_att then
            let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
            let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
            (false, true, k_att, (ctx.ePin k p').1, zb)
          else acc)
        (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)).1 = false →
        (Fin.foldl m
          (fun acc (i : Fin m) =>
            let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
            if ctx.matchInt x k p' k_att then
              let own := ctx.bundleOwner x k_att
              let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
            else if ctx.matchOut x k p' k_att then
              let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
              (false, true, k_att, (ctx.ePin k p').1, zb)
            else acc)
          (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)).2.2.2.1 = (ctx.ePin k p').1) ∧
      ((Fin.foldl m
        (fun acc (i : Fin m) =>
          let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          if ctx.matchInt x k p' k_att then
            let own := ctx.bundleOwner x k_att
            let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
            (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
          else if ctx.matchOut x k p' k_att then
            let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
            let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
            (false, true, k_att, (ctx.ePin k p').1, zb)
          else acc)
        (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)).1 = true →
        let r := Fin.foldl m
          (fun acc (i : Fin m) =>
            let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
            if ctx.matchInt x k p' k_att then
              let own := ctx.bundleOwner x k_att
              let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
            else if ctx.matchOut x k p' k_att then
              let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
              (false, true, k_att, (ctx.ePin k p').1, zb)
            else acc)
          (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)
        ctx.matchInt x k p' r.2.2.1 = true ∧
        r.2.1 = false ∧
        r.2.2.2.1 = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x r.2.2.1).2.1.1 * ctx.M_W +
          ((ctx.portDesc x k p').2.1 - ctx.pktVal x r.2.2.1 6)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      by_cases hI : ctx.matchInt x k p' ⟨m, hm⟩ = true
      · rw [if_pos hI]; exact ⟨fun h => by simp at h, fun _ => ⟨hI, rfl, rfl⟩⟩
      · rw [if_neg hI]
        by_cases hO : ctx.matchOut x k p' ⟨m, hm⟩ = true
        · rw [if_pos hO]; exact ⟨fun _ => rfl, fun h => by simp at h⟩
        · rw [if_neg hO]; exact ih (by omega)
  exact hgen ctx.N_pkt le_rfl

private lemma portRoute_lt (x : Fin ctx.ℓ → Bool) (hval : ctx.validBit x = true)
    (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    (ctx.portRoute x k p').2.2.2.1 < ctx.E_tot := by
  obtain ⟨hF, hT⟩ := ctx.portRoute_spec x k p'
  cases h1 : (ctx.portRoute x k p').1
  · rw [hF h1]; exact (ctx.ePin k p').2
  · obtain ⟨hmI, _, heq⟩ := hT h1
    rw [heq]
    simp only [matchInt, decide_eq_true_eq] at hmI
    obtain ⟨_, hown1, _, _, _, hoff_lt⟩ := hmI
    have hown := ctx.bundleOwner_spec x (ctx.portRoute x k p').2.2.1 hown1
    simp only [validBit, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hWle : ctx.pktVal x (ctx.bundleOwner x (ctx.portRoute x k p').2.2.1).2.1 3 ≤ ctx.M_W :=
      (hval.1.2 (ctx.bundleOwner x (ctx.portRoute x k p').2.2.1).2.1 hown.1).1
    have hW_eq : (ctx.bundleOwner x (ctx.portRoute x k p').2.2.1).2.2 =
        ctx.pktVal x (ctx.bundleOwner x (ctx.portRoute x k p').2.2.1).2.1 3 := hown.2.2.2
    have hoff_mw : (ctx.portDesc x k p').2.1 - ctx.pktVal x (ctx.portRoute x k p').2.2.1 6 < ctx.M_W := by
      omega
    exact ctx.eBundle_lt (ctx.bundleOwner x (ctx.portRoute x k p').2.2.1).2.1
      ⟨(ctx.portDesc x k p').2.1 - ctx.pktVal x (ctx.portRoute x k p').2.2.1 6, hoff_mw⟩

private lemma portRoute_ge_pin (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    ctx.N_pkt * ctx.M_E ≤ (ctx.portRoute x k p').2.2.2.1 := by
  obtain ⟨hF, hT⟩ := ctx.portRoute_spec x k p'
  cases h1 : (ctx.portRoute x k p').1
  · rw [hF h1]; exact (ctx.ePin_bounds k p').1
  · obtain ⟨_, _, heq⟩ := hT h1
    rw [heq]; have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
    omega

private def rootVertTable (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt)
    (i : Fin ctx.nV_r) (a : Fin (ctx.deg_r i) → Bool) : ZMod p :=
  let nP := Nat.clog 2 (ctx.numPos0 + 1)
  let ℓ_tab := nP + ctx.ν + ctx.w + 3
  let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + ctx.g_tab) → Bool := fun inp =>
    Fin.foldl ctx.g_tab
      (fun wv g =>
        Function.update wv ⟨ℓ_tab + 1 + g.1, by omega⟩
          (ctx.gateFn g (wv ⟨ctx.in1 g, by have := ctx.hin1 g; omega⟩)
                        (wv ⟨ctx.in2 g, by have := ctx.hin2 g; omega⟩)))
      (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
  let hasData : Bool := decide (ctx.pktVal x k 5 = 1)
  let kData : ℕ := k.1 + 1 + (ctx.rowOf i).1
  let inp : Fin ℓ_tab → Bool := fun j =>
    if _h1 : j.1 < nP then Nat.testBit (ctx.posOf i).1 j.1
    else if h2 : j.1 < nP + ctx.s_exp then Nat.testBit (ctx.rowOf i).1 (j.1 - nP)
    else if h3 : j.1 < nP + ctx.ν then
      ctx.pktBit x k 4 ⟨j.1 - (nP + ctx.s_exp), by have := ctx.hμw; omega⟩
    else if h4 : j.1 < nP + ctx.ν + ctx.w then
      if hkD : hasData = true ∧ kData < ctx.N_pkt then
        ctx.pktBit x ⟨kData, hkD.2⟩ 8 ⟨j.1 - (nP + ctx.ν), by omega⟩
      else false
    else
      let q := j.1 - (nP + ctx.ν + ctx.w)
      if hq : q < ctx.deg_r i then a ⟨q, hq⟩ else false
  if circEval inp ctx.tabOut then (1 : ZMod p) else 0

private def privActive (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (e : Fin ctx.M_E) : Bool :=
  ctx.validBit x &&
  (if ctx.pktVal x k 0 = 1 then
     decide (ctx.pktVal x k 3 = 0 ∧ e.1 < ctx.nE_r)
   else if ctx.pktVal x k 0 = 3 then
     if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then
       decide (e.1 < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numIntEdges)
     else false
   else false)

private def bundleActive (x : Fin ctx.ℓ → Bool) (k₀ : Fin ctx.N_pkt) (off : Fin ctx.M_W) : Bool :=
  ctx.validBit x && decide (ctx.pktVal x k₀ 0 = 6 ∧ off.1 < ctx.pktVal x k₀ 3)

private def memVertDeg (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ) : ℕ :=
  if ctx.validBit x = true then
    if ctx.pktVal x k 0 = 1 then
      if hv : ctx.pktVal x k 3 < ctx.H then
        if hv0 : ctx.pktVal x k 3 = 0 then
          if hi : i < ctx.nV_r then ctx.deg_r ⟨i, hi⟩ else 0
        else
          if hi : i < (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).numVerts
          then (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).deg ⟨i, hi⟩ else 0
      else 0
    else if ctx.pktVal x k 0 = 3 then
      if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then
        if hi : i < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numVerts
        then (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).deg ⟨i, hi⟩ else 0
      else 0
    else 0
  else 0

private lemma memVertDeg_le_three (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ) :
    ctx.memVertDeg x k i ≤ 3 := by
  unfold memVertDeg
  split_ifs <;> first | exact ctx.hdeg_r _ | exact (ctx.hNR_spec _ _).1 _ | exact (ctx.hAux_spec _).1 _ | omega

private lemma memVertDeg_root {x k i} (hval : ctx.validBit x = true) (ht1 : ctx.pktVal x k 0 = 1)
    (hv : ctx.pktVal x k 3 < ctx.H) (hv0 : ctx.pktVal x k 3 = 0) (hi : i < ctx.nV_r) :
    ctx.memVertDeg x k i = ctx.deg_r ⟨i, hi⟩ := by
  unfold memVertDeg; rw [if_pos hval, if_pos ht1, dif_pos hv, dif_pos hv0, dif_pos hi]

private lemma memVertDeg_nr {x k i} (hval : ctx.validBit x = true) (ht1 : ctx.pktVal x k 0 = 1)
    (hv : ctx.pktVal x k 3 < ctx.H) (hv0 : ctx.pktVal x k 3 ≠ 0)
    (hi : i < (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).numVerts) :
    ctx.memVertDeg x k i = (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).deg ⟨i, hi⟩ := by
  unfold memVertDeg; rw [if_pos hval, if_pos ht1, dif_pos hv, dif_neg hv0, dif_pos hi]

private lemma memVertDeg_aux {x k i} (hval : ctx.validBit x = true) (ht1 : ctx.pktVal x k 0 ≠ 1)
    (ht3 : ctx.pktVal x k 0 = 3) (ha : ctx.pktVal x k 3 < ctx.numAuxTypes)
    (hi : i < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numVerts) :
    ctx.memVertDeg x k i = (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).deg ⟨i, hi⟩ := by
  unfold memVertDeg; rw [if_pos hval, if_neg ht1, if_pos ht3, dif_pos ha, dif_pos hi]

private def memVertWire (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ)
    (q : Fin (ctx.memVertDeg x k i)) : Fin ctx.E_tot :=
  if hval : ctx.validBit x = true then
    if htag1 : ctx.pktVal x k 0 = 1 then
      if hv : ctx.pktVal x k 3 < ctx.H then
        if hv0 : ctx.pktVal x k 3 = 0 then
          if hi : i < ctx.nV_r then
            have hq : q.1 < ctx.deg_r ⟨i, hi⟩ := (ctx.memVertDeg_root hval htag1 hv hv0 hi) ▸ q.2
            match ctx.wire_r ⟨i, hi⟩ ⟨q.1, hq⟩ with
            | Sum.inl e => ctx.ePriv k ⟨e.1, lt_of_lt_of_le e.2 (le_max_left _ _)⟩
            | Sum.inr p' =>
              let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
              ⟨(ctx.portRoute x k pExt).2.2.2.1, ctx.portRoute_lt x hval k pExt⟩
          else ⟨0, ctx.E_tot_pos⟩
        else
          let net := ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0
          if hi : i < net.numVerts then
            have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_nr hval htag1 hv hv0 hi) ▸ q.2
            match net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
            | Sum.inl e => absurd (show e.1 < 0 by have h0 := (ctx.hNR_spec ⟨ctx.pktVal x k 3, hv⟩ hv0).2.2.1; have he := e.2; dsimp [net] at he; omega) (Nat.not_lt_zero _)
            | Sum.inr p' =>
              let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
              ⟨(ctx.portRoute x k pExt).2.2.2.1, ctx.portRoute_lt x hval k pExt⟩
          else ⟨0, ctx.E_tot_pos⟩
      else ⟨0, ctx.E_tot_pos⟩
    else if htag3 : ctx.pktVal x k 0 = 3 then
      if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then
        let net := ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩
        if hi : i < net.numVerts then
          have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_aux hval htag1 htag3 ha hi) ▸ q.2
          match net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
          | Sum.inl e =>
            ctx.ePriv k ⟨e.1, lt_of_lt_of_le (lt_of_lt_of_le e.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩
          | Sum.inr p' =>
            let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
            ⟨(ctx.portRoute x k pExt).2.2.2.1, ctx.portRoute_lt x hval k pExt⟩
        else ⟨0, ctx.E_tot_pos⟩
      else ⟨0, ctx.E_tot_pos⟩
    else ⟨0, ctx.E_tot_pos⟩
  else ⟨0, ctx.E_tot_pos⟩

private def memVertTable (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ)
    (a : Fin (ctx.memVertDeg x k i) → Bool) : ZMod p :=
  if hval : ctx.validBit x = true then
    if htag1 : ctx.pktVal x k 0 = 1 then
      if hv : ctx.pktVal x k 3 < ctx.H then
        if hv0 : ctx.pktVal x k 3 = 0 then
          if hi : i < ctx.nV_r then
            have hdeg := ctx.memVertDeg_root hval htag1 hv hv0 hi
            ctx.rootVertTable x k ⟨i, hi⟩ (fun q => a ⟨q.1, hdeg.symm ▸ q.2⟩)
          else 1
        else
          let net := ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0
          if hi : i < net.numVerts then
            have hdeg := ctx.memVertDeg_nr hval htag1 hv hv0 hi
            net.table ⟨i, hi⟩ (fun q => a ⟨q.1, hdeg.symm ▸ q.2⟩)
          else 1
      else 1
    else if htag3 : ctx.pktVal x k 0 = 3 then
      if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then
        let net := ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩
        if hi : i < net.numVerts then
          have hdeg := ctx.memVertDeg_aux hval htag1 htag3 ha hi
          net.table ⟨i, hi⟩ (fun q => a ⟨q.1, hdeg.symm ▸ q.2⟩)
        else 1
      else 1
    else 1
  else 1

private def memExtPort (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ)
    (q : Fin (ctx.memVertDeg x k i)) : Option (Fin ctx.M_ext) :=
  if hval : ctx.validBit x = true then
    if htag1 : ctx.pktVal x k 0 = 1 then
      if hv : ctx.pktVal x k 3 < ctx.H then
        if hv0 : ctx.pktVal x k 3 = 0 then
          if hi : i < ctx.nV_r then
            have hq : q.1 < ctx.deg_r ⟨i, hi⟩ := (ctx.memVertDeg_root hval htag1 hv hv0 hi) ▸ q.2
            match ctx.wire_r ⟨i, hi⟩ ⟨q.1, hq⟩ with
            | Sum.inl _ => none
            | Sum.inr p' => some ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
          else none
        else
          let net := ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0
          if hi : i < net.numVerts then
            have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_nr hval htag1 hv hv0 hi) ▸ q.2
            match net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
            | Sum.inl _ => none
            | Sum.inr p' => some ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
          else none
      else none
    else if htag3 : ctx.pktVal x k 0 = 3 then
      if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then
        let net := ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩
        if hi : i < net.numVerts then
          have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_aux hval htag1 htag3 ha hi) ▸ q.2
          match net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
          | Sum.inl _ => none
          | Sum.inr p' => some ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
        else none
      else none
    else none
  else none

private lemma memVertWire_eq_of_eq {x k₁ k₂ i} (hk : k₁ = k₂) (q₁ : Fin (ctx.memVertDeg x k₁ i)) :
    ctx.memVertWire x k₂ i (hk ▸ q₁) = ctx.memVertWire x k₁ i q₁ := by subst hk; rfl

private lemma memExtPort_eq_of_eq {x k₁ k₂ i} (hk : k₁ = k₂) (q₁ : Fin (ctx.memVertDeg x k₁ i)) :
    ctx.memExtPort x k₂ i (hk ▸ q₁) = ctx.memExtPort x k₁ i q₁ := by subst hk; rfl

private lemma fin_cast_val {α : Type} {f : α → ℕ} {a b : α} (h : a = b) (q : Fin (f a)) :
    (h ▸ q : Fin (f b)).1 = q.1 := by subst h; rfl

-- Clean vertex range decoders (no opaque `let`/`have` inside `vertDeg`/`vertWire`/`vertTable`)
private def vMemK (v : Fin ctx.V_tot) (h1 : v.1 < ctx.N_pkt * ctx.M_V) : Fin ctx.N_pkt :=
  ⟨v.1 / ctx.M_V, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩

private def vPinK (v : Fin ctx.V_tot) (h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext))
    (h1 : ¬ v.1 < ctx.N_pkt * ctx.M_V) : Fin ctx.N_pkt :=
  ⟨(v.1 - ctx.N_pkt * ctx.M_V) / ctx.M_ext, Nat.div_lt_of_lt_mul (by
    have hmul : ctx.N_pkt * (ctx.M_V + ctx.M_ext) = ctx.N_pkt * ctx.M_V + ctx.M_ext * ctx.N_pkt := by ring
    omega)⟩

private def vPinP (v : Fin ctx.V_tot) (h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext))
    (h1 : ¬ v.1 < ctx.N_pkt * ctx.M_V) : Fin ctx.M_ext :=
  ⟨(v.1 - ctx.N_pkt * ctx.M_V) % ctx.M_ext, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at h2; omega)⟩

private def vKillPrivK (v : Fin ctx.V_tot) (h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E))
    (h2 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)) : Fin ctx.N_pkt :=
  ⟨(v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext)) / ctx.M_E, Nat.div_lt_of_lt_mul (by
    have hmul : ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) =
        ctx.N_pkt * (ctx.M_V + ctx.M_ext) + ctx.M_E * ctx.N_pkt := by ring
    omega)⟩

private def vKillPrivE (v : Fin ctx.V_tot) (h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E))
    (h2 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)) : Fin ctx.M_E :=
  ⟨(v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext)) % ctx.M_E, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at h3; omega)⟩

private def vKillBundK (v : Fin ctx.V_tot) (h3 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) : Fin ctx.N_pkt :=
  ⟨(v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) / ctx.M_W, Nat.div_lt_of_lt_mul (by
    have hmul : ctx.V_tot = ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + ctx.M_W * ctx.N_pkt := by unfold V_tot; ring
    have := v.2; omega)⟩

private def vKillBundOff (v : Fin ctx.V_tot) (_h3 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) : Fin ctx.M_W :=
  ⟨(v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩

private def vertDeg (x : Fin ctx.ℓ → Bool) (v : Fin ctx.V_tot) : ℕ :=
  if h1 : v.1 < ctx.N_pkt * ctx.M_V then
    ctx.memVertDeg x (ctx.vMemK v h1) (v.1 % ctx.M_V)
  else if _h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) then
    1
  else if h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) then
    if ctx.privActive x (ctx.vKillPrivK v h3 _h2) (ctx.vKillPrivE v h3 _h2) then 0 else 1
  else
    if ctx.bundleActive x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) then 0 else 1

private lemma vertDeg_le_three (x : Fin ctx.ℓ → Bool) (v : Fin ctx.V_tot) :
    ctx.vertDeg x v ≤ 3 := by
  unfold vertDeg
  split_ifs
  · exact ctx.memVertDeg_le_three _ _ _
  · omega
  · omega
  · omega
  · omega
  · omega

private def vertWire (x : Fin ctx.ℓ → Bool) (v : Fin ctx.V_tot) (q : Fin (ctx.vertDeg x v)) :
    Fin ctx.E_tot ⊕ Fin 0 :=
  Sum.inl <|
  if h1 : v.1 < ctx.N_pkt * ctx.M_V then
    have hq : q.1 < ctx.memVertDeg x (ctx.vMemK v h1) (v.1 % ctx.M_V) := by
      have := q.2; simp only [vertDeg, h1, dite_true] at this; exact this
    ctx.memVertWire x (ctx.vMemK v h1) (v.1 % ctx.M_V) ⟨q.1, hq⟩
  else if h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) then
    ctx.ePin (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)
  else if h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) then
    ctx.ePriv (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2)
  else
    ctx.eBundle (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3)

private def vertTable (x : Fin ctx.ℓ → Bool) (v : Fin ctx.V_tot)
    (a : Fin (ctx.vertDeg x v) → Bool) : ZMod p :=
  if h1 : v.1 < ctx.N_pkt * ctx.M_V then
    have hdeg : ctx.vertDeg x v = ctx.memVertDeg x (ctx.vMemK v h1) (v.1 % ctx.M_V) := by
      simp only [vertDeg, h1, dite_true]
    ctx.memVertTable x (ctx.vMemK v h1) (v.1 % ctx.M_V) (fun q => a ⟨q.1, hdeg.symm ▸ q.2⟩)
  else if h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) then
    have hdeg : ctx.vertDeg x v = 1 := by simp only [vertDeg, h1, h2, dite_false, dite_true]
    let r := ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)
    let target : Bool := if ctx.validBit x && r.2.1 then r.2.2.2.2 else false
    if a ⟨0, by rw [hdeg]; norm_num⟩ == target then 1 else 0
  else if h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) then
    if hp : ctx.privActive x (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) = true then 1
    else
      have hdeg : ctx.vertDeg x v = 1 := by
        unfold vertDeg; rw [dif_neg h1, dif_neg h2, dif_pos h3, if_neg hp]
      if a ⟨0, by rw [hdeg]; norm_num⟩ == false then 1 else 0
  else
    if hb : ctx.bundleActive x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) = true then 1
    else
      have hdeg : ctx.vertDeg x v = 1 := by
        unfold vertDeg; rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg hb]
      if a ⟨0, by rw [hdeg]; norm_num⟩ == false then 1 else 0

private lemma memVertWire_cases (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ)
    (q : Fin (ctx.memVertDeg x k i)) :
    ctx.validBit x = true ∧
    ((∃ (_htag1 : ctx.pktVal x k 0 = 1) (_hv : ctx.pktVal x k 3 < ctx.H) (_hv0 : ctx.pktVal x k 3 = 0)
        (hi : i < ctx.nV_r) (hq : q.1 < ctx.deg_r ⟨i, hi⟩),
        match ctx.wire_r ⟨i, hi⟩ ⟨q.1, hq⟩ with
        | Sum.inl e => ctx.memVertWire x k i q = ctx.ePriv k ⟨e.1, lt_of_lt_of_le e.2 (le_max_left _ _)⟩
        | Sum.inr p' =>
            let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
            (ctx.memVertWire x k i q).1 = (ctx.portRoute x k pExt).2.2.2.1 ∧
            ctx.memExtPort x k i q = some pExt) ∨
     (∃ (_htag1 : ctx.pktVal x k 0 = 1) (hv : ctx.pktVal x k 3 < ctx.H) (hv0 : ctx.pktVal x k 3 ≠ 0)
        (hi : i < (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).numVerts)
        (hq : q.1 < (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).deg ⟨i, hi⟩)
        (p' : Fin (ctx.localDeg ⟨ctx.pktVal x k 3, hv⟩)),
        (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).wire ⟨i, hi⟩ ⟨q.1, hq⟩ = Sum.inr p' ∧
        let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
        (ctx.memVertWire x k i q).1 = (ctx.portRoute x k pExt).2.2.2.1 ∧
        ctx.memExtPort x k i q = some pExt) ∨
     (∃ (_htag3 : ctx.pktVal x k 0 = 3) (ha : ctx.pktVal x k 3 < ctx.numAuxTypes)
        (hi : i < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numVerts)
        (hq : q.1 < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).deg ⟨i, hi⟩),
        match (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
        | Sum.inl e => ctx.memVertWire x k i q = ctx.ePriv k ⟨e.1, lt_of_lt_of_le (lt_of_lt_of_le e.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩
        | Sum.inr p' =>
            let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
            (ctx.memVertWire x k i q).1 = (ctx.portRoute x k pExt).2.2.2.1 ∧
            ctx.memExtPort x k i q = some pExt)) := by
  have hq2 : q.1 < ctx.memVertDeg x k i := q.2
  have hval : ctx.validBit x = true := by
    by_contra hnv
    have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_neg hnv]
    omega
  refine ⟨hval, ?_⟩
  by_cases htag1 : ctx.pktVal x k 0 = 1
  · have hv : ctx.pktVal x k 3 < ctx.H := by
      by_contra hnv
      have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_pos htag1, dif_neg hnv]
      omega
    by_cases hv0 : ctx.pktVal x k 3 = 0
    · have hi : i < ctx.nV_r := by
        by_contra hni
        have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_pos htag1, dif_pos hv, dif_pos hv0, dif_neg hni]
        omega
      have hq : q.1 < ctx.deg_r ⟨i, hi⟩ := (ctx.memVertDeg_root hval htag1 hv hv0 hi) ▸ q.2
      left; refine ⟨htag1, hv, hv0, hi, hq, ?_⟩
      cases hwr : ctx.wire_r ⟨i, hi⟩ ⟨q.1, hq⟩ with
      | inl e => unfold memVertWire; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_pos hv0, dif_pos hi]; dsimp only; rw [hwr]
      | inr p' =>
        constructor
        · unfold memVertWire; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_pos hv0, dif_pos hi]; dsimp only; rw [hwr]
        · unfold memExtPort; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_pos hv0, dif_pos hi]; dsimp only; rw [hwr]
    · let net := ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0
      have hi : i < net.numVerts := by
        by_contra hni
        have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_pos htag1, dif_pos hv, dif_neg hv0, dif_neg hni]
        omega
      have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_nr hval htag1 hv hv0 hi) ▸ q.2
      right; left
      cases hw : net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
      | inl e => exact absurd (show e.1 < 0 by have h0 := (ctx.hNR_spec ⟨ctx.pktVal x k 3, hv⟩ hv0).2.2.1; have he := e.2; dsimp [net] at he; omega) (Nat.not_lt_zero _)
      | inr p' =>
        refine ⟨htag1, hv, hv0, hi, hq, p', hw, ?_, ?_⟩
        · unfold memVertWire; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_neg hv0, dif_pos hi]; dsimp only; rw [hw]
        · unfold memExtPort; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_neg hv0, dif_pos hi]; dsimp only; rw [hw]
  · have htag3 : ctx.pktVal x k 0 = 3 := by
      by_contra hnt3
      have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_neg htag1, if_neg hnt3]
      omega
    have ha : ctx.pktVal x k 3 < ctx.numAuxTypes := by
      by_contra hna
      have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_neg htag1, if_pos htag3, dif_neg hna]
      omega
    let net := ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩
    have hi : i < net.numVerts := by
      by_contra hni
      have h0 : ctx.memVertDeg x k i = 0 := by unfold memVertDeg; rw [if_pos hval, if_neg htag1, if_pos htag3, dif_pos ha, dif_neg hni]
      omega
    have hq : q.1 < net.deg ⟨i, hi⟩ := (ctx.memVertDeg_aux hval htag1 htag3 ha hi) ▸ q.2
    right; right; refine ⟨htag3, ha, hi, hq, ?_⟩
    cases hwa : net.wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
    | inl e => unfold memVertWire; rw [dif_pos hval, dif_neg htag1, dif_pos htag3, dif_pos ha, dif_pos hi]; dsimp only; rw [hwa]
    | inr p' =>
      constructor
      · unfold memVertWire; rw [dif_pos hval, dif_neg htag1, dif_pos htag3, dif_pos ha, dif_pos hi]; dsimp only; rw [hwa]
      · unfold memExtPort; rw [dif_pos hval, dif_neg htag1, dif_pos htag3, dif_pos ha, dif_pos hi]; dsimp only; rw [hwa]

private lemma memExtPort_of_ge (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (i : ℕ)
    (q : Fin (ctx.memVertDeg x k i)) (hge : ctx.N_pkt * ctx.M_E ≤ (ctx.memVertWire x k i q).1) :
    ctx.validBit x = true ∧
    ∃ p' : Fin ctx.M_ext,
      ctx.memExtPort x k i q = some p' ∧
      (ctx.portRoute x k p').2.2.2.1 = (ctx.memVertWire x k i q).1 ∧
      (ctx.pktVal x k 0 = 1 → ∃ hv : ctx.pktVal x k 3 < ctx.H, p'.1 < ctx.localDeg ⟨ctx.pktVal x k 3, hv⟩) := by
  obtain ⟨hval, hc⟩ := ctx.memVertWire_cases x k i q
  refine ⟨hval, ?_⟩
  rcases hc with ⟨htag1, hv, hv0, hi, hq, hm⟩ | ⟨htag1, hv, hv0, hi, hq, p', _, hm1, hm2⟩ | ⟨htag3, ha, hi, hq, hm⟩
  · cases hwr : ctx.wire_r ⟨i, hi⟩ ⟨q.1, hq⟩ with
    | inl e' =>
      rw [hwr] at hm; rw [hm] at hge
      have := ctx.ePriv_lt_bound k ⟨e'.1, lt_of_lt_of_le e'.2 (le_max_left _ _)⟩; omega
    | inr p' =>
      rw [hwr] at hm
      exact ⟨⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩,
        hm.2, hm.1.symm, fun _ => ⟨hv, by convert p'.2⟩⟩
  · exact ⟨⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩,
      hm2, hm1.symm, fun _ => ⟨hv, p'.2⟩⟩
  · cases hwa : (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).wire ⟨i, hi⟩ ⟨q.1, hq⟩ with
    | inl e' =>
      rw [hwa] at hm; rw [hm] at hge
      have := ctx.ePriv_lt_bound k ⟨e'.1, lt_of_lt_of_le (lt_of_lt_of_le e'.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩; omega
    | inr p' =>
      rw [hwa] at hm
      exact ⟨⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩,
        hm.2, hm.1.symm, fun ht => by omega⟩

private lemma memExtPort_inj (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt)
    (i₁ i₂ : ℕ) (q₁ : Fin (ctx.memVertDeg x k i₁)) (q₂ : Fin (ctx.memVertDeg x k i₂))
    (p' : Fin ctx.M_ext)
    (hp₁ : ctx.memExtPort x k i₁ q₁ = some p') (hp₂ : ctx.memExtPort x k i₂ q₂ = some p') :
    i₁ = i₂ ∧ q₁.1 = q₂.1 := by
  obtain ⟨hval, hc₁⟩ := ctx.memVertWire_cases x k i₁ q₁
  obtain ⟨_, hc₂⟩ := ctx.memVertWire_cases x k i₂ q₂
  rcases hc₁ with ⟨htag1, hv, hv0, hi₁, hq₁, _⟩ | ⟨htag1, hv, hv0, hi₁, hq₁, p₁', hwp₁, _⟩ | ⟨htag3, ha, hi₁, hq₁, _⟩
  · unfold memExtPort at hp₁; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_pos hv0, dif_pos hi₁] at hp₁
    dsimp only at hp₁
    cases hwr₁ : ctx.wire_r ⟨i₁, hi₁⟩ ⟨q₁.1, hq₁⟩ with
    | inl _ => rw [hwr₁] at hp₁; simp at hp₁
    | inr p₁' =>
      rw [hwr₁] at hp₁; have hp1v : p₁'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₁)
      rcases hc₂ with ⟨_, _, _, hi₂, hq₂, _⟩ | ⟨_, _, hv0₂, _, _, _, _, _⟩ | ⟨ht3₂, _, _, _, _⟩
      · unfold memExtPort at hp₂; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_pos hv0, dif_pos hi₂] at hp₂
        dsimp only at hp₂
        cases hwr₂ : ctx.wire_r ⟨i₂, hi₂⟩ ⟨q₂.1, hq₂⟩ with
        | inl _ => rw [hwr₂] at hp₂; simp at hp₂
        | inr p₂' =>
          rw [hwr₂] at hp₂; have hp2v : p₂'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₂)
          have hpeq : p₁' = p₂' := Fin.ext (by omega); subst hpeq
          let s1 : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) := ⟨⟨i₁, hi₁⟩, ⟨q₁.1, hq₁⟩⟩
          let s2 : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) := ⟨⟨i₂, hi₂⟩, ⟨q₂.1, hq₂⟩⟩
          have hs1 : s1 ∈ Finset.univ.filter (fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) => ctx.wire_r vp.1 vp.2 = Sum.inr p₁') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr₁⟩
          have hs2 : s2 ∈ Finset.univ.filter (fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) => ctx.wire_r vp.1 vp.2 = Sum.inr p₁') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr₂⟩
          have hseq : s1 = s2 := Finset.card_le_one.mp (ctx.hext_r p₁') s1 hs1 s2 hs2
          exact ⟨congrArg (fun z => z.1.1) hseq, congrArg (fun z => z.2.1) hseq⟩
      · exact absurd hv0 hv0₂
      · omega
  · unfold memExtPort at hp₁; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_neg hv0, dif_pos hi₁] at hp₁
    dsimp only at hp₁; rw [hwp₁] at hp₁
    have hp1v : p₁'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₁)
    rcases hc₂ with ⟨_, _, hv0₂, _, _, _⟩ | ⟨_, _, _, hi₂, hq₂, p₂', hwp₂, _⟩ | ⟨ht3₂, _, _, _, _⟩
    · exact absurd hv0₂ hv0
    · unfold memExtPort at hp₂; rw [dif_pos hval, dif_pos htag1, dif_pos hv, dif_neg hv0, dif_pos hi₂] at hp₂
      dsimp only at hp₂; rw [hwp₂] at hp₂
      have hp2v : p₂'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₂)
      let net := ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0
      have hpeq : p₁' = p₂' := Fin.ext (by omega); subst hpeq
      let s1 : Σ i : Fin net.numVerts, Fin (net.deg i) := ⟨⟨i₁, hi₁⟩, ⟨q₁.1, hq₁⟩⟩
      let s2 : Σ i : Fin net.numVerts, Fin (net.deg i) := ⟨⟨i₂, hi₂⟩, ⟨q₂.1, hq₂⟩⟩
      have hs1 : s1 ∈ Finset.univ.filter (fun vp : Σ i : Fin net.numVerts, Fin (net.deg i) => net.wire vp.1 vp.2 = Sum.inr p₁') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp₁⟩
      have hs2 : s2 ∈ Finset.univ.filter (fun vp : Σ i : Fin net.numVerts, Fin (net.deg i) => net.wire vp.1 vp.2 = Sum.inr p₁') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp₂⟩
      have hseq : s1 = s2 := Finset.card_le_one.mp (net.ext_deg_le_one p₁') s1 hs1 s2 hs2
      exact ⟨congrArg (fun z => z.1.1) hseq, congrArg (fun z => z.2.1) hseq⟩
    · omega
  · have hnt1 : ctx.pktVal x k 0 ≠ 1 := by omega
    let net := ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩
    unfold memExtPort at hp₁; rw [dif_pos hval, dif_neg hnt1, dif_pos htag3, dif_pos ha, dif_pos hi₁] at hp₁
    dsimp only at hp₁
    cases hwa₁ : net.wire ⟨i₁, hi₁⟩ ⟨q₁.1, hq₁⟩ with
    | inl _ => rw [hwa₁] at hp₁; simp at hp₁
    | inr p₁' =>
      rw [hwa₁] at hp₁; have hp1v : p₁'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₁)
      rcases hc₂ with ⟨ht1₂, _, _, _, _, _⟩ | ⟨ht1₂, _, _, _, _, _, _, _⟩ | ⟨_, _, hi₂, hq₂, _⟩
      · omega
      · omega
      · unfold memExtPort at hp₂; rw [dif_pos hval, dif_neg hnt1, dif_pos htag3, dif_pos ha, dif_pos hi₂] at hp₂
        dsimp only at hp₂
        cases hwa₂ : net.wire ⟨i₂, hi₂⟩ ⟨q₂.1, hq₂⟩ with
        | inl _ => rw [hwa₂] at hp₂; simp at hp₂
        | inr p₂' =>
          rw [hwa₂] at hp₂; have hp2v : p₂'.1 = p'.1 := congrArg Fin.val (Option.some.inj hp₂)
          have hpeq : p₁' = p₂' := Fin.ext (by omega); subst hpeq
          let s1 : Σ i : Fin net.numVerts, Fin (net.deg i) := ⟨⟨i₁, hi₁⟩, ⟨q₁.1, hq₁⟩⟩
          let s2 : Σ i : Fin net.numVerts, Fin (net.deg i) := ⟨⟨i₂, hi₂⟩, ⟨q₂.1, hq₂⟩⟩
          have hs1 : s1 ∈ Finset.univ.filter (fun vp : Σ i : Fin net.numVerts, Fin (net.deg i) => net.wire vp.1 vp.2 = Sum.inr p₁') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa₁⟩
          have hs2 : s2 ∈ Finset.univ.filter (fun vp : Σ i : Fin net.numVerts, Fin (net.deg i) => net.wire vp.1 vp.2 = Sum.inr p₁') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa₂⟩
          have hseq : s1 = s2 := Finset.card_le_one.mp (net.ext_deg_le_one p₁') s1 hs1 s2 hs2
          exact ⟨congrArg (fun z => z.1.1) hseq, congrArg (fun z => z.2.1) hseq⟩

/-- Unconditional `int_deg_le_two` for `cellEvalNet x` on ANY `x : Fin ctx.ℓ → Bool`! -/
private lemma vertWire_int_deg_le_two (x : Fin ctx.ℓ → Bool) (e : Fin ctx.E_tot) :
    (Finset.univ.filter fun vp : Σ v : Fin ctx.V_tot, Fin (ctx.vertDeg x v) =>
      ctx.vertWire x vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
  let S_all := Finset.univ.filter fun vp : Σ v : Fin ctx.V_tot, Fin (ctx.vertDeg x v) =>
    ctx.vertWire x vp.1 vp.2 = Sum.inl e
  change S_all.card ≤ 2
  -- Helper to cast `q : Fin (vertDeg x v)` to `Fin (memVertDeg x (vMemK v h1) (v.1 % M_V))`
  let castQ : ∀ (v : Fin ctx.V_tot) (h1 : v.1 < ctx.N_pkt * ctx.M_V),
      Fin (ctx.vertDeg x v) → Fin (ctx.memVertDeg x (ctx.vMemK v h1) (v.1 % ctx.M_V)) :=
    fun v h1 q => ⟨q.1, by have := q.2; simp only [vertDeg, h1, dite_true] at this; exact this⟩
  have hwire1 : ∀ (v : Fin ctx.V_tot) (h1 : v.1 < ctx.N_pkt * ctx.M_V) (q : Fin (ctx.vertDeg x v)),
      ctx.vertWire x v q = Sum.inl (ctx.memVertWire x (ctx.vMemK v h1) (v.1 % ctx.M_V) (castQ v h1 q)) := by
    intro v h1 q; simp only [vertWire, h1, dite_true, castQ]
  by_cases he1 : e.1 < ctx.N_pkt * ctx.M_E
  · -- Case 1: e = ePriv k₀ e₀
    have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
    let k₀ : Fin ctx.N_pkt := ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩
    let e₀ : Fin ctx.M_E := ⟨e.1 % ctx.M_E, Nat.mod_lt e.1 hME⟩
    have he_eq : e = ctx.ePriv k₀ e₀ := Fin.ext (by dsimp [ePriv, k₀, e₀]; rw [mul_comm]; exact (Nat.div_add_mod e.1 ctx.M_E).symm)
    by_cases hact : ctx.privActive x k₀ e₀ = true
    · -- Active private edge: only Range 1 at packet k₀ can hit e
      have hsub : ∀ vp ∈ S_all, ∃ (hv1 : vp.1.1 < ctx.N_pkt * ctx.M_V), ctx.vMemK vp.1 hv1 = k₀ := by
        intro vp hvp
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        by_cases hv1 : vp.1.1 < ctx.N_pkt * ctx.M_V
        · rw [hwire1 vp.1 hv1 vp.2] at hvp
          have hew : ctx.memVertWire x (ctx.vMemK vp.1 hv1) (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2) = e := Sum.inl.inj hvp
          refine ⟨hv1, ?_⟩
          obtain ⟨_, hc⟩ := ctx.memVertWire_cases x (ctx.vMemK vp.1 hv1) (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2)
          rcases hc with ⟨_, _, _, hi, hq, hm⟩ | ⟨_, _, _, _, _, p', _, hm1, _⟩ | ⟨_, _, hi, hq, hm⟩
          · cases hwr : ctx.wire_r ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨(castQ vp.1 hv1 vp.2).1, hq⟩ with
            | inl e' =>
              rw [hwr, hew, he_eq] at hm
              have hv_eq := congrArg Fin.val hm; dsimp [ePriv] at hv_eq
              exact Fin.ext (mul_add_inj (lt_of_lt_of_le e'.2 (le_max_left _ _)) e₀.2 hv_eq.symm).1
            | inr p' =>
              rw [hwr, hew] at hm
              have hge := ctx.portRoute_ge_pin x (ctx.vMemK vp.1 hv1) ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
              omega
          · rw [hew] at hm1
            have hge := ctx.portRoute_ge_pin x (ctx.vMemK vp.1 hv1) ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
            omega
          · cases hwa : (ctx.auxNet _).wire ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨(castQ vp.1 hv1 vp.2).1, hq⟩ with
            | inl e' =>
              rw [hwa, hew, he_eq] at hm
              have hv_eq := congrArg Fin.val hm; dsimp [ePriv] at hv_eq
              exact Fin.ext (mul_add_inj (lt_of_lt_of_le (lt_of_lt_of_le e'.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)) e₀.2 hv_eq.symm).1
            | inr p' =>
              rw [hwa, hew] at hm
              have hge := ctx.portRoute_ge_pin x (ctx.vMemK vp.1 hv1) ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
              omega
        · exfalso
          by_cases hv2 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
          · simp only [vertWire, hv1, hv2, dite_false, dite_true] at hvp
            have heq := congrArg Fin.val (Sum.inl.inj hvp)
            have := (ctx.ePin_bounds (ctx.vPinK vp.1 hv2 hv1) (ctx.vPinP vp.1 hv2 hv1)).1; omega
          · by_cases hv3 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
            · simp only [vertWire, hv1, hv2, hv3, dite_false, dite_true] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              rw [he_eq] at heq; dsimp [ePriv] at heq
              have hke := mul_add_inj (ctx.vKillPrivE vp.1 hv3 hv2).2 e₀.2 heq
              have hk_same : ctx.vKillPrivK vp.1 hv3 hv2 = k₀ := Fin.ext hke.1
              have he_same : ctx.vKillPrivE vp.1 hv3 hv2 = e₀ := Fin.ext hke.2
              have hq2 := vp.2.2; simp only [vertDeg, hv1, hv2, hv3, dite_false, dite_true, hk_same, he_same, hact, ite_true] at hq2
              omega
            · simp only [vertWire, hv1, hv2, hv3, dite_false] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              have hge := ctx.eBundle_ge_bound (ctx.vKillBundK vp.1 hv3) (ctx.vKillBundOff vp.1 hv3)
              have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
              omega
      unfold privActive at hact; simp only [Bool.and_eq_true] at hact
      obtain ⟨hval, hact2⟩ := hact
      by_cases ht1 : ctx.pktVal x k₀ 0 = 1
      · simp only [ht1, ite_true, decide_eq_true_eq] at hact2
        obtain ⟨hv0, he0_lt⟩ := hact2
        let T := Finset.univ.filter fun vp : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i) =>
          ctx.wire_r vp.1 vp.2 = Sum.inl ⟨e₀.1, he0_lt⟩
        have hmem_map : ∀ vp : { vp // vp ∈ S_all },
            ∃ (hi : vp.1.1.1 % ctx.M_V < ctx.nV_r) (hq : vp.1.2.1 < ctx.deg_r ⟨vp.1.1.1 % ctx.M_V, hi⟩),
              (⟨⟨vp.1.1.1 % ctx.M_V, hi⟩, ⟨vp.1.2.1, hq⟩⟩ : Σ i : Fin ctx.nV_r, Fin (ctx.deg_r i)) ∈ T := by
          intro ⟨vp, hvp⟩
          obtain ⟨hv1, hk_eq⟩ := hsub vp hvp
          have hvp' : ctx.memVertWire x k₀ (vp.1.1 % ctx.M_V) (hk_eq ▸ castQ vp.1 hv1 vp.2) = e := by
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
            rw [hwire1 vp.1 hv1 vp.2] at hvp
            rw [ctx.memVertWire_eq_of_eq hk_eq]
            exact Sum.inl.inj hvp
          obtain ⟨_, hc⟩ := ctx.memVertWire_cases x k₀ (vp.1.1 % ctx.M_V) (hk_eq ▸ castQ vp.1 hv1 vp.2)
          have hqval : (hk_eq ▸ castQ vp.1 hv1 vp.2 : Fin (ctx.memVertDeg x k₀ (vp.1.1 % ctx.M_V))).1 = vp.2.1 :=
            fin_cast_val (f := fun k => ctx.memVertDeg x k (vp.1.1 % ctx.M_V)) hk_eq (castQ vp.1 hv1 vp.2)
          rcases hc with ⟨_, _, _, hi, hq, hm⟩ | ⟨_, _, hv0', _, _, _, _, _⟩ | ⟨ht3', _, _, _, _⟩
          · rw [hqval] at hq
            refine ⟨hi, hq, ?_⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            have hqeq : (⟨(hk_eq ▸ castQ vp.1 hv1 vp.2).1, by rw [hqval]; exact hq⟩ : Fin (ctx.deg_r ⟨vp.1.1 % ctx.M_V, hi⟩)) = ⟨vp.2.1, hq⟩ := Fin.ext hqval
            rw [hqeq] at hm
            cases hwr : ctx.wire_r ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨vp.2.1, hq⟩ with
            | inl e' =>
              rw [hwr, hvp', he_eq] at hm
              have hval_eq := congrArg Fin.val hm; dsimp [ePriv] at hval_eq
              exact congrArg Sum.inl (Fin.ext (mul_add_inj (lt_of_lt_of_le e'.2 (le_max_left _ _)) e₀.2 hval_eq.symm).2)
            | inr p' =>
              rw [hwr, hvp'] at hm
              have hge := ctx.portRoute_ge_pin x k₀ ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
              omega
          · exact absurd hv0 hv0'
          · omega
        let f : { vp // vp ∈ S_all } → { tp // tp ∈ T } := fun vp =>
          let h := hmem_map vp
          ⟨⟨⟨vp.1.1.1 % ctx.M_V, h.choose⟩, ⟨vp.1.2.1, h.choose_spec.choose⟩⟩, h.choose_spec.choose_spec⟩
        have hf_inj : Function.Injective f := by
          intro ⟨vp1, h1⟩ ⟨vp2, h2⟩ heqf
          have hval1 := congrArg (fun z => z.1.1.1) heqf
          have hval2 := congrArg (fun z => z.1.2.1) heqf
          dsimp [f] at hval1 hval2
          obtain ⟨hv1, hk1⟩ := hsub vp1 h1
          obtain ⟨hv2, hk2⟩ := hsub vp2 h2
          have hdiv1 : vp1.1.1 / ctx.M_V = k₀.1 := congrArg Fin.val hk1
          have hdiv2 : vp2.1.1 / ctx.M_V = k₀.1 := congrArg Fin.val hk2
          have hv_eq : vp1.1 = vp2.1 := Fin.ext (by
            have d1 := Nat.div_add_mod vp1.1.1 ctx.M_V; have d2 := Nat.div_add_mod vp2.1.1 ctx.M_V
            rw [hdiv1, hval1] at d1; rw [hdiv2] at d2; omega)
          apply Subtype.ext
          cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
            dsimp at hv_eq hval2; subst hv_eq; exact congrArg (Sigma.mk v1) (Fin.ext hval2)
        have hle : S_all.card ≤ T.card := by
          rw [← Fintype.card_coe S_all, ← Fintype.card_coe T]
          exact Fintype.card_le_of_injective f hf_inj
        exact le_trans hle (ctx.hint_r ⟨e₀.1, he0_lt⟩)
      · simp only [ht1, ite_false] at hact2
        by_cases ht3 : ctx.pktVal x k₀ 0 = 3
        · simp only [ht3, ite_true] at hact2
          by_cases ha : ctx.pktVal x k₀ 3 < ctx.numAuxTypes
          · simp only [ha, dite_true, decide_eq_true_eq] at hact2
            let net := ctx.auxNet ⟨ctx.pktVal x k₀ 3, ha⟩
            let T := Finset.univ.filter fun vp : Σ i : Fin net.numVerts, Fin (net.deg i) =>
              net.wire vp.1 vp.2 = Sum.inl ⟨e₀.1, hact2⟩
            have hmem_map : ∀ vp : { vp // vp ∈ S_all },
                ∃ (hi : vp.1.1.1 % ctx.M_V < net.numVerts) (hq : vp.1.2.1 < net.deg ⟨vp.1.1.1 % ctx.M_V, hi⟩),
                  (⟨⟨vp.1.1.1 % ctx.M_V, hi⟩, ⟨vp.1.2.1, hq⟩⟩ : Σ i : Fin net.numVerts, Fin (net.deg i)) ∈ T := by
              intro ⟨vp, hvp⟩
              obtain ⟨hv1, hk_eq⟩ := hsub vp hvp
              have hvp' : ctx.memVertWire x k₀ (vp.1.1 % ctx.M_V) (hk_eq ▸ castQ vp.1 hv1 vp.2) = e := by
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
                rw [hwire1 vp.1 hv1 vp.2] at hvp
                rw [ctx.memVertWire_eq_of_eq hk_eq]
                exact Sum.inl.inj hvp
              obtain ⟨_, hc⟩ := ctx.memVertWire_cases x k₀ (vp.1.1 % ctx.M_V) (hk_eq ▸ castQ vp.1 hv1 vp.2)
              have hqval : (hk_eq ▸ castQ vp.1 hv1 vp.2 : Fin (ctx.memVertDeg x k₀ (vp.1.1 % ctx.M_V))).1 = vp.2.1 :=
                fin_cast_val (f := fun k => ctx.memVertDeg x k (vp.1.1 % ctx.M_V)) hk_eq (castQ vp.1 hv1 vp.2)
              rcases hc with ⟨ht1', _, _, _, _, _⟩ | ⟨ht1', _, _, _, _, _, _, _⟩ | ⟨_, _, hi, hq, hm⟩
              · omega
              · omega
              · rw [hqval] at hq
                refine ⟨hi, hq, ?_⟩
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                have hqeq : (⟨(hk_eq ▸ castQ vp.1 hv1 vp.2).1, by rw [hqval]; exact hq⟩ : Fin (net.deg ⟨vp.1.1 % ctx.M_V, hi⟩)) = ⟨vp.2.1, hq⟩ := Fin.ext hqval
                rw [hqeq] at hm
                cases hwa : net.wire ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨vp.2.1, hq⟩ with
                | inl e' =>
                  rw [hwa, hvp', he_eq] at hm
                  have hval_eq := congrArg Fin.val hm; dsimp [ePriv] at hval_eq
                  exact congrArg Sum.inl (Fin.ext (mul_add_inj (lt_of_lt_of_le (lt_of_lt_of_le e'.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)) e₀.2 hval_eq.symm).2)
                | inr p' =>
                  rw [hwa, hvp'] at hm
                  have hge := ctx.portRoute_ge_pin x k₀ ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
                  omega
            let f : { vp // vp ∈ S_all } → { tp // tp ∈ T } := fun vp =>
              let h := hmem_map vp
              ⟨⟨⟨vp.1.1.1 % ctx.M_V, h.choose⟩, ⟨vp.1.2.1, h.choose_spec.choose⟩⟩, h.choose_spec.choose_spec⟩
            have hf_inj : Function.Injective f := by
              intro ⟨vp1, h1⟩ ⟨vp2, h2⟩ heqf
              have hval1 := congrArg (fun z => z.1.1.1) heqf
              have hval2 := congrArg (fun z => z.1.2.1) heqf
              dsimp [f] at hval1 hval2
              obtain ⟨hv1, hk1⟩ := hsub vp1 h1
              obtain ⟨hv2, hk2⟩ := hsub vp2 h2
              have hdiv1 : vp1.1.1 / ctx.M_V = k₀.1 := congrArg Fin.val hk1
              have hdiv2 : vp2.1.1 / ctx.M_V = k₀.1 := congrArg Fin.val hk2
              have hv_eq : vp1.1 = vp2.1 := Fin.ext (by
                have d1 := Nat.div_add_mod vp1.1.1 ctx.M_V; have d2 := Nat.div_add_mod vp2.1.1 ctx.M_V
                rw [hdiv1, hval1] at d1; rw [hdiv2] at d2; omega)
              apply Subtype.ext
              cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
                dsimp at hv_eq hval2; subst hv_eq; exact congrArg (Sigma.mk v1) (Fin.ext hval2)
            have hle : S_all.card ≤ T.card := by
              rw [← Fintype.card_coe S_all, ← Fintype.card_coe T]
              exact Fintype.card_le_of_injective f hf_inj
            exact le_trans hle (net.int_deg_le_two ⟨e₀.1, hact2⟩)
          · simp only [ha, dite_false] at hact2; exact absurd hact2 Bool.false_ne_true
        · simp only [ht3, ite_false] at hact2; exact absurd hact2 Bool.false_ne_true
    · -- Inactive private edge: only Range 3 killer vertex (k₀, e₀) can hit e (card ≤ 1 ≤ 2)
      have hcard1 : S_all.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun vp1 h1 vp2 h2 => ?_
        have huniq : ∀ vp ∈ S_all, vp.1.1 = ctx.N_pkt * (ctx.M_V + ctx.M_ext) + k₀.1 * ctx.M_E + e₀.1 ∧ vp.2.1 = 0 := by
          intro vp hvp
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          by_cases hv1 : vp.1.1 < ctx.N_pkt * ctx.M_V
          · exfalso
            rw [hwire1 vp.1 hv1 vp.2] at hvp
            have hew := Sum.inl.inj hvp
            let k := ctx.vMemK vp.1 hv1
            obtain ⟨hval, hc⟩ := ctx.memVertWire_cases x k (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2)
            rcases hc with ⟨htag1, hv, hv0, hi, hq, hm⟩ | ⟨_, _, _, _, _, p', _, hm1, _⟩ | ⟨htag3, ha, hi, hq, hm⟩
            · cases hwr : ctx.wire_r ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨(castQ vp.1 hv1 vp.2).1, hq⟩ with
              | inl e' =>
                rw [hwr, hew, he_eq] at hm
                have hv_eq := congrArg Fin.val hm; dsimp [ePriv] at hv_eq
                have hke := mul_add_inj (lt_of_lt_of_le e'.2 (le_max_left _ _)) e₀.2 hv_eq.symm
                have hkeq : k = k₀ := Fin.ext hke.1
                rw [hkeq] at htag1 hv0
                apply hact; unfold privActive
                simp only [hval, htag1, hv0, Bool.true_and, ite_true, decide_eq_true_eq]
                exact ⟨trivial, by rw [← hke.2]; exact e'.2⟩
              | inr p' =>
                rw [hwr, hew] at hm
                have hge := ctx.portRoute_ge_pin x k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
                omega
            · rw [hew] at hm1
              have hge := ctx.portRoute_ge_pin x k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
              omega
            · cases hwa : (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).wire ⟨vp.1.1 % ctx.M_V, hi⟩ ⟨(castQ vp.1 hv1 vp.2).1, hq⟩ with
              | inl e' =>
                rw [hwa, hew, he_eq] at hm
                have hv_eq := congrArg Fin.val hm; dsimp [ePriv] at hv_eq
                have hke := mul_add_inj (lt_of_lt_of_le (lt_of_lt_of_le e'.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)) e₀.2 hv_eq.symm
                have hkeq : k = k₀ := Fin.ext hke.1
                have ha' : ctx.pktVal x k₀ 3 < ctx.numAuxTypes := by rw [← hkeq]; exact ha
                have htag3' : ctx.pktVal x k₀ 0 = 3 := by rw [← hkeq]; exact htag3
                have he_aux : (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numIntEdges =
                    (ctx.auxNet ⟨ctx.pktVal x k₀ 3, ha'⟩).numIntEdges :=
                  congrArg (fun a : Fin ctx.numAuxTypes => (ctx.auxNet a).numIntEdges)
                    (Fin.ext (congrArg (fun kk => ctx.pktVal x kk 3) hkeq))
                have he0' : e₀.1 < (ctx.auxNet ⟨ctx.pktVal x k₀ 3, ha'⟩).numIntEdges := by
                  have := e'.2; omega
                apply hact; unfold privActive
                have hnt1 : ctx.pktVal x k₀ 0 ≠ 1 := by omega
                rw [if_neg hnt1, if_pos htag3', dif_pos ha']
                simp only [hval, Bool.true_and, decide_eq_true_eq]
                exact he0'
              | inr p' =>
                rw [hwa, hew] at hm
                have hge := ctx.portRoute_ge_pin x k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
                omega
          · by_cases hv2 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
            · exfalso; simp only [vertWire, hv1, hv2, dite_false, dite_true] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              have := (ctx.ePin_bounds (ctx.vPinK vp.1 hv2 hv1) (ctx.vPinP vp.1 hv2 hv1)).1; omega
            · by_cases hv3 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
              · simp only [vertWire, hv1, hv2, hv3, dite_false, dite_true] at hvp
                have heq := congrArg Fin.val (Sum.inl.inj hvp)
                rw [he_eq] at heq; dsimp [ePriv, vKillPrivK, vKillPrivE] at heq
                have hke := mul_add_inj (Nat.mod_lt _ hME) e₀.2 heq
                have hdm := Nat.div_add_mod (vp.1.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext)) ctx.M_E
                rw [hke.1, hke.2, mul_comm] at hdm
                have hq2 : vp.2.1 < ctx.vertDeg x vp.1 := vp.2.2
                have hdeg_le : ctx.vertDeg x vp.1 ≤ 1 := by
                  unfold vertDeg; rw [dif_neg hv1, dif_neg hv2, dif_pos hv3]; split_ifs <;> omega
                omega
              · exfalso; simp only [vertWire, hv1, hv2, hv3, dite_false] at hvp
                have heq := congrArg Fin.val (Sum.inl.inj hvp)
                have hge := ctx.eBundle_ge_bound (ctx.vKillBundK vp.1 hv3) (ctx.vKillBundOff vp.1 hv3)
                have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
                omega
        have u1 := huniq vp1 h1; have u2 := huniq vp2 h2
        have hv_eq : vp1.1 = vp2.1 := Fin.ext (by omega)
        cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
          dsimp at hv_eq u1 u2; subst hv_eq; exact congrArg (Sigma.mk v1) (Fin.ext (by omega))
      omega
  · by_cases he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext)
    · -- Case 2: e = ePin k₀ p₀ (≤ 1 from Range 1 + ≤ 1 from Range 2 = ≤ 2)
      have hMext : 0 < ctx.M_ext := Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at he2; omega
      have hidx_lt : e.1 - ctx.N_pkt * ctx.M_E < ctx.N_pkt * ctx.M_ext := by
        have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_ext := by ring
        omega
      let k₀ : Fin ctx.N_pkt := ⟨(e.1 - ctx.N_pkt * ctx.M_E) / ctx.M_ext, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_ext ctx.N_pkt]; exact hidx_lt)⟩
      let p₀ : Fin ctx.M_ext := ⟨(e.1 - ctx.N_pkt * ctx.M_E) % ctx.M_ext, Nat.mod_lt _ hMext⟩
      have he_eq : e = ctx.ePin k₀ p₀ := Fin.ext (by
        dsimp [ePin, k₀, p₀]
        have hdm := Nat.div_add_mod (e.1 - ctx.N_pkt * ctx.M_E) ctx.M_ext
        rw [mul_comm] at hdm; omega)
      let S1 := S_all.filter fun vp => vp.1.1 < ctx.N_pkt * ctx.M_V
      let S2 := S_all.filter fun vp => ¬ (vp.1.1 < ctx.N_pkt * ctx.M_V)
      have hsplit : S_all.card = S1.card + S2.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext vp; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : vp.1.1 < ctx.N_pkt * ctx.M_V <;> simp [h]
      have hS1 : S1.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun vp1 h1 vp2 h2 => ?_
        simp only [S1, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have h1e : ctx.memVertWire x (ctx.vMemK vp1.1 h1.2) (vp1.1.1 % ctx.M_V) (castQ vp1.1 h1.2 vp1.2) = e :=
          Sum.inl.inj (by rw [← hwire1 vp1.1 h1.2 vp1.2]; exact h1.1)
        have h2e : ctx.memVertWire x (ctx.vMemK vp2.1 h2.2) (vp2.1.1 % ctx.M_V) (castQ vp2.1 h2.2 vp2.2) = e :=
          Sum.inl.inj (by rw [← hwire1 vp2.1 h2.2 vp2.2]; exact h2.1)
        obtain ⟨_, p1, hp1, he1', _⟩ := ctx.memExtPort_of_ge x (ctx.vMemK vp1.1 h1.2) (vp1.1.1 % ctx.M_V) (castQ vp1.1 h1.2 vp1.2) (by rw [h1e]; omega)
        obtain ⟨_, p2, hp2, he2', _⟩ := ctx.memExtPort_of_ge x (ctx.vMemK vp2.1 h2.2) (vp2.1.1 % ctx.M_V) (castQ vp2.1 h2.2 vp2.2) (by rw [h2e]; omega)
        rw [h1e] at he1'; rw [h2e] at he2'
        have hkp : ∀ (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext),
            (ctx.portRoute x k p').2.2.2.1 = e.1 → k = k₀ ∧ p' = p₀ := by
          intro k p' hep
          obtain ⟨hF, hT⟩ := ctx.portRoute_spec x k p'
          cases hr1 : (ctx.portRoute x k p').1
          · rw [hF hr1, he_eq] at hep; dsimp [ePin] at hep
            have heq' : k.1 * ctx.M_ext + p'.1 = k₀.1 * ctx.M_ext + p₀.1 := by omega
            have := mul_add_inj p'.2 p₀.2 heq'
            exact ⟨Fin.ext this.1, Fin.ext this.2⟩
          · obtain ⟨_, _, hbd⟩ := hT hr1; rw [hbd] at hep; omega
        have hk1p1 := hkp (ctx.vMemK vp1.1 h1.2) p1 he1'
        have hk2p2 := hkp (ctx.vMemK vp2.1 h2.2) p2 he2'
        have hk12 : ctx.vMemK vp1.1 h1.2 = ctx.vMemK vp2.1 h2.2 := hk1p1.1.trans hk2p2.1.symm
        rw [hk1p1.2] at hp1; rw [hk2p2.2] at hp2
        have hp2' : ctx.memExtPort x (ctx.vMemK vp1.1 h1.2) (vp2.1.1 % ctx.M_V) (hk12.symm ▸ castQ vp2.1 h2.2 vp2.2) = some p₀ := by
          rw [ctx.memExtPort_eq_of_eq hk12.symm]; exact hp2
        have hiq := ctx.memExtPort_inj x (ctx.vMemK vp1.1 h1.2) (vp1.1.1 % ctx.M_V) (vp2.1.1 % ctx.M_V)
          (castQ vp1.1 h1.2 vp1.2) (hk12.symm ▸ castQ vp2.1 h2.2 vp2.2) p₀ hp1 hp2'
        have hq2val : (hk12.symm ▸ castQ vp2.1 h2.2 vp2.2 : Fin (ctx.memVertDeg x (ctx.vMemK vp1.1 h1.2) (vp2.1.1 % ctx.M_V))).1 = vp2.2.1 :=
          fin_cast_val (f := fun k => ctx.memVertDeg x k (vp2.1.1 % ctx.M_V)) hk12.symm (castQ vp2.1 h2.2 vp2.2)
        have hdiv_eq : vp1.1.1 / ctx.M_V = vp2.1.1 / ctx.M_V := congrArg Fin.val hk12
        have hv_eq : vp1.1 = vp2.1 := Fin.ext (by
          have d1 := Nat.div_add_mod vp1.1.1 ctx.M_V; have d2 := Nat.div_add_mod vp2.1.1 ctx.M_V
          rw [hdiv_eq, hiq.1] at d1; omega)
        cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
          dsimp at hv_eq; subst hv_eq
          exact congrArg (Sigma.mk v1) (Fin.ext (by rw [← hq2val]; exact hiq.2))
      have hS2 : S2.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun vp1 h1 vp2 h2 => ?_
        have huniq : ∀ vp ∈ S2, vp.1.1 = ctx.N_pkt * ctx.M_V + k₀.1 * ctx.M_ext + p₀.1 ∧ vp.2.1 = 0 := by
          intro vp hvp
          simp only [S2, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          obtain ⟨hvp, hv1⟩ := hvp
          by_cases hv2 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
          · simp only [vertWire, hv1, hv2, dite_false, dite_true] at hvp
            have heq := congrArg Fin.val (Sum.inl.inj hvp)
            rw [he_eq] at heq; dsimp [ePin, vPinK, vPinP] at heq
            have heq' : (vp.1.1 - ctx.N_pkt * ctx.M_V) / ctx.M_ext * ctx.M_ext + (vp.1.1 - ctx.N_pkt * ctx.M_V) % ctx.M_ext =
                k₀.1 * ctx.M_ext + p₀.1 := by omega
            have hkp := mul_add_inj (Nat.mod_lt _ hMext) p₀.2 heq'
            have hdm := Nat.div_add_mod (vp.1.1 - ctx.N_pkt * ctx.M_V) ctx.M_ext
            rw [hkp.1, hkp.2, mul_comm] at hdm
            have hq2 := vp.2.2; simp only [vertDeg, hv1, hv2, dite_false, dite_true] at hq2
            omega
          · exfalso
            by_cases hv3 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
            · simp only [vertWire, hv1, hv2, hv3, dite_false, dite_true] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              have := ctx.ePriv_lt_bound (ctx.vKillPrivK vp.1 hv3 hv2) (ctx.vKillPrivE vp.1 hv3 hv2)
              omega
            · simp only [vertWire, hv1, hv2, hv3, dite_false] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              have hge := ctx.eBundle_ge_bound (ctx.vKillBundK vp.1 hv3) (ctx.vKillBundOff vp.1 hv3)
              omega
        have u1 := huniq vp1 h1; have u2 := huniq vp2 h2
        have hv_eq : vp1.1 = vp2.1 := Fin.ext (by omega)
        cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
          dsimp at hv_eq u1 u2; subst hv_eq; exact congrArg (Sigma.mk v1) (Fin.ext (by omega))
      omega
    · -- Case 3: e = eBundle k₀ off₀
      have hMW : 0 < ctx.M_W := ctx.hMW1
      have hidx_lt : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
        have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
        have := e.2; omega
      let k₀ : Fin ctx.N_pkt := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx_lt)⟩
      let off₀ : Fin ctx.M_W := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, Nat.mod_lt _ hMW⟩
      have he_eq : e = ctx.eBundle k₀ off₀ := Fin.ext (by
        dsimp [eBundle, k₀, off₀]
        have hdm := Nat.div_add_mod (e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) ctx.M_W
        rw [mul_comm] at hdm; omega)
      have hge_priv : ctx.N_pkt * ctx.M_E ≤ e.1 := by
        have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hr1_hit : ∀ (vp : Σ v : Fin ctx.V_tot, Fin (ctx.vertDeg x v))
          (hv1 : vp.1.1 < ctx.N_pkt * ctx.M_V), ctx.vertWire x vp.1 vp.2 = Sum.inl e →
          ctx.validBit x = true ∧ ctx.bundleActive x k₀ off₀ = true ∧
          ∃ p' : Fin ctx.M_ext,
            let k := ctx.vMemK vp.1 hv1
            let k_att := (ctx.portRoute x k p').2.2.1
            ctx.memExtPort x k (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2) = some p' ∧
            ctx.matchInt x k p' k_att = true ∧
            ctx.pktVal x k_att 0 = 4 ∧
            ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
            ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2 ∧
            (ctx.portDesc x k p').2.1 = ctx.pktVal x k_att 6 + off₀.1 ∧
            (ctx.pktVal x k 0 = 1 → ∃ hv : ctx.pktVal x k 3 < ctx.H, p'.1 < ctx.localDeg ⟨ctx.pktVal x k 3, hv⟩) := by
        intro vp hv1 hvp
        have hew : ctx.memVertWire x (ctx.vMemK vp.1 hv1) (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2) = e :=
          Sum.inl.inj (by rw [← hwire1 vp.1 hv1 vp.2]; exact hvp)
        obtain ⟨hval, p', hp_some, hep, hploc⟩ :=
          ctx.memExtPort_of_ge x (ctx.vMemK vp.1 hv1) (vp.1.1 % ctx.M_V) (castQ vp.1 hv1 vp.2) (by rw [hew]; exact hge_priv)
        rw [hew] at hep
        let k := ctx.vMemK vp.1 hv1
        obtain ⟨hF, hT⟩ := ctx.portRoute_spec x k p'
        cases hr1 : (ctx.portRoute x k p').1
        · rw [hF hr1] at hep
          have := (ctx.ePin_bounds k p').2; omega
        · obtain ⟨hmI, _, hbd⟩ := hT hr1
          let k_att := (ctx.portRoute x k p').2.2.1
          have hmI' := hmI
          simp only [matchInt, decide_eq_true_eq] at hmI'
          obtain ⟨ht4, hown1, _, _, hle, hoff_lt⟩ := hmI'
          have hown := ctx.bundleOwner_spec x k_att hown1
          have hval' := hval
          simp only [validBit, Bool.and_eq_true, decide_eq_true_eq] at hval'
          have hWle : ctx.pktVal x (ctx.bundleOwner x k_att).2.1 3 ≤ ctx.M_W :=
            (hval'.1.2 (ctx.bundleOwner x k_att).2.1 hown.1).1
          have hW_eq : (ctx.bundleOwner x k_att).2.2 = ctx.pktVal x (ctx.bundleOwner x k_att).2.1 3 := hown.2.2.2
          have hoff_mw : (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6 < ctx.M_W := by
            dsimp only [k_att] at hW_eq hWle ⊢; omega
          rw [hbd, he_eq] at hep; dsimp [eBundle] at hep
          have heq' : (ctx.bundleOwner x k_att).2.1.1 * ctx.M_W + ((ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6) =
              k₀.1 * ctx.M_W + off₀.1 := by dsimp only [k_att, k] at hep ⊢; omega
          have hko := mul_add_inj hoff_mw off₀.2 heq'
          have hkeq : (ctx.bundleOwner x k_att).2.1 = k₀ := Fin.ext hko.1
          rw [hkeq] at hown
          have hba : ctx.bundleActive x k₀ off₀ = true := by
            unfold bundleActive
            simp only [hval, Bool.true_and, decide_eq_true_eq]
            exact ⟨hown.1, by have hwe := hown.2.2.2; have hko2 := hko.2; dsimp only [k_att, k] at hwe hko2 hoff_lt ⊢; omega⟩
          exact ⟨hval, hba, p', hp_some, hmI, ht4, hown.2.1.symm, hown.2.2.1.symm,
            by have hko2 := hko.2; dsimp only [k_att, k] at hko2 hle ⊢; omega, hploc⟩
      by_cases hact : ctx.bundleActive x k₀ off₀ = true
      · -- Active bundle edge: only Range 1 can hit e, injective into matching tag-4 packets (card ≤ 2)
        have hsub : ∀ vp ∈ S_all, vp.1.1 < ctx.N_pkt * ctx.M_V := by
          intro vp hvp
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          by_contra hv1
          by_cases hv2 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
          · simp only [vertWire, hv1, hv2, dite_false, dite_true] at hvp
            have heq := congrArg Fin.val (Sum.inl.inj hvp)
            have := (ctx.ePin_bounds (ctx.vPinK vp.1 hv2 hv1) (ctx.vPinP vp.1 hv2 hv1)).2; omega
          · by_cases hv3 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
            · simp only [vertWire, hv1, hv2, hv3, dite_false, dite_true] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              have := ctx.ePriv_lt_bound (ctx.vKillPrivK vp.1 hv3 hv2) (ctx.vKillPrivE vp.1 hv3 hv2)
              omega
            · simp only [vertWire, hv1, hv2, hv3, dite_false] at hvp
              have heq := congrArg Fin.val (Sum.inl.inj hvp)
              rw [he_eq] at heq; dsimp [eBundle] at heq
              have heq' : (ctx.vKillBundK vp.1 hv3).1 * ctx.M_W + (ctx.vKillBundOff vp.1 hv3).1 = k₀.1 * ctx.M_W + off₀.1 := by omega
              have hko := mul_add_inj (ctx.vKillBundOff vp.1 hv3).2 off₀.2 heq'
              have hk_same : ctx.vKillBundK vp.1 hv3 = k₀ := Fin.ext hko.1
              have hoff_same : ctx.vKillBundOff vp.1 hv3 = off₀ := Fin.ext hko.2
              have hq2 := vp.2.2; simp only [vertDeg, hv1, hv2, hv3, dite_false, hk_same, hoff_same, hact, ite_true] at hq2
              omega
        unfold bundleActive at hact; simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
        obtain ⟨hval, ht6, _⟩ := hact
        have hval' := hval; simp only [validBit, Bool.and_eq_true, decide_eq_true_eq] at hval'
        let T := Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
          ctx.pktVal x k_att 0 = 4 ∧
          ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
          ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2
        have hTcard : T.card ≤ 2 := (hval'.1.2 k₀ ht6).2
        have hmap_ex : ∀ vp : { vp // vp ∈ S_all },
            ∃ k_att : Fin ctx.N_pkt, k_att ∈ T ∧
              ∃ (hv1 : vp.1.1.1 < ctx.N_pkt * ctx.M_V) (p' : Fin ctx.M_ext),
                ctx.memExtPort x (ctx.vMemK vp.1.1 hv1) (vp.1.1.1 % ctx.M_V) (castQ vp.1.1 hv1 vp.1.2) = some p' ∧
                ctx.matchInt x (ctx.vMemK vp.1.1 hv1) p' k_att = true ∧
                (ctx.portDesc x (ctx.vMemK vp.1.1 hv1) p').2.1 = ctx.pktVal x k_att 6 + off₀.1 ∧
                (ctx.pktVal x (ctx.vMemK vp.1.1 hv1) 0 = 1 →
                  ∃ hv : ctx.pktVal x (ctx.vMemK vp.1.1 hv1) 3 < ctx.H,
                    p'.1 < ctx.localDeg ⟨ctx.pktVal x (ctx.vMemK vp.1.1 hv1) 3, hv⟩) := by
          intro ⟨vp, hvp⟩
          have hv1 := hsub vp hvp
          have hvp' : ctx.vertWire x vp.1 vp.2 = Sum.inl e := by
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp; exact hvp
          obtain ⟨_, _, p', hp_some, hmI, ht4, hc1, hc7, hoff, hploc⟩ := hr1_hit vp hv1 hvp'
          refine ⟨(ctx.portRoute x (ctx.vMemK vp.1 hv1) p').2.2.1, ?_, hv1, p', hp_some, hmI, hoff, hploc⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht4, hc1, hc7⟩
        let f : { vp // vp ∈ S_all } → { k_att // k_att ∈ T } := fun vp =>
          ⟨(hmap_ex vp).choose, (hmap_ex vp).choose_spec.1⟩
        have hf_inj : Function.Injective f := by
          intro ⟨vp1, h1⟩ ⟨vp2, h2⟩ heqf
          have hka_eq : (hmap_ex ⟨vp1, h1⟩).choose = (hmap_ex ⟨vp2, h2⟩).choose := congrArg Subtype.val heqf
          obtain ⟨_, hv1, p1, hp1_some, hmI1, hoff1, hploc1⟩ := (hmap_ex ⟨vp1, h1⟩).choose_spec
          obtain ⟨_, hv2, p2, hp2_some, hmI2, hoff2, hploc2⟩ := (hmap_ex ⟨vp2, h2⟩).choose_spec
          rw [← hka_eq] at hmI2 hoff2
          set k1 := ctx.vMemK vp1.1 hv1
          set k2 := ctx.vMemK vp2.1 hv2
          simp only [matchInt, decide_eq_true_eq] at hmI1 hmI2
          have hk_eq : k1 = k2 := by
            by_contra hne
            rcases hmI1.2.2.2.1 with ⟨ht1_1, hf0_1, hf1_1, _, _⟩ | ⟨ht3_1, hf0_1, hf1_1⟩
            · rcases hmI2.2.2.2.1 with ⟨ht1_2, _, hf1_2, _, _⟩ | ⟨_, hf0_2, _⟩
              · exact hval'.1.1.1 k1 k2 hne (by omega) (Or.inl ht1_1) ⟨by omega, by omega⟩
              · omega
            · rcases hmI2.2.2.2.1 with ⟨_, hf0_2, _⟩ | ⟨ht3_2, _, hf1_2⟩
              · omega
              · exact hval'.1.1.1 k1 k2 hne (by omega) (Or.inr ht3_1) ⟨by omega, by omega⟩
          rw [← hk_eq] at hmI2 hoff2 hploc2
          have hp12 : p1 = p2 := by
            rcases hmI1.2.2.2.1 with ⟨ht1, _, _, heA4, hdA5⟩ | ⟨ht3, _, _⟩
            · rcases hmI2.2.2.2.1 with ⟨_, _, _, heB4, hdB5⟩ | ⟨ht3', _, _⟩
              · obtain ⟨hv, hp1_lt⟩ := hploc1 ht1
                obtain ⟨_, hp2_lt⟩ := hploc2 ht1
                let vH : Fin ctx.H := ⟨ctx.pktVal x k1 3, hv⟩
                have hpd1 : ctx.portDesc x k1 p1 =
                    ((ctx.localPort vH ⟨p1.1, hp1_lt⟩).1.1, (ctx.localPort vH ⟨p1.1, hp1_lt⟩).2.1.1,
                     if (ctx.localPort vH ⟨p1.1, hp1_lt⟩).2.2 then 1 else 0) := by
                  unfold portDesc; rw [dif_pos ht1, dif_pos hv, dif_pos hp1_lt]
                have hpd2 : ctx.portDesc x k1 p2 =
                    ((ctx.localPort vH ⟨p2.1, hp2_lt⟩).1.1, (ctx.localPort vH ⟨p2.1, hp2_lt⟩).2.1.1,
                     if (ctx.localPort vH ⟨p2.1, hp2_lt⟩).2.2 then 1 else 0) := by
                  unfold portDesc; rw [dif_pos ht1, dif_pos hv, dif_pos hp2_lt]
                rw [hpd1] at heA4 hdA5 hoff1; rw [hpd2] at heB4 hdB5 hoff2
                dsimp only at heA4 hdA5 hoff1 heB4 hdB5 hoff2
                have hlp_eq : ctx.localPort vH ⟨p1.1, hp1_lt⟩ = ctx.localPort vH ⟨p2.1, hp2_lt⟩ := by
                  have h1e : (ctx.localPort vH ⟨p1.1, hp1_lt⟩).1 = (ctx.localPort vH ⟨p2.1, hp2_lt⟩).1 := Fin.ext (by omega)
                  have h2u : (ctx.localPort vH ⟨p1.1, hp1_lt⟩).2.1 = (ctx.localPort vH ⟨p2.1, hp2_lt⟩).2.1 := Fin.ext (by omega)
                  have h2b : (ctx.localPort vH ⟨p1.1, hp1_lt⟩).2.2 = (ctx.localPort vH ⟨p2.1, hp2_lt⟩).2.2 := by
                    cases b1 : (ctx.localPort vH ⟨p1.1, hp1_lt⟩).2.2 <;>
                      cases b2 : (ctx.localPort vH ⟨p2.1, hp2_lt⟩).2.2
                    · rfl
                    · rw [b1] at hdA5; rw [b2] at hdB5; simp only [Bool.false_eq_true, ite_true, ite_false] at hdA5 hdB5; omega
                    · rw [b1] at hdA5; rw [b2] at hdB5; simp only [Bool.false_eq_true, ite_true, ite_false] at hdA5 hdB5; omega
                    · rfl
                  cases lpA : ctx.localPort vH ⟨p1.1, hp1_lt⟩ with | mk eA uA =>
                    cases lpB : ctx.localPort vH ⟨p2.1, hp2_lt⟩ with | mk eB uB =>
                      rw [lpA, lpB] at h1e h2u h2b; dsimp at h1e h2u h2b
                      subst h1e; cases uA; cases uB; dsimp at h2u h2b; subst h2u; subst h2b; rfl
                exact Fin.ext (congrArg (Fin.val : Fin (ctx.localDeg vH) → ℕ) (ctx.hlocalPort_inj vH hlp_eq))
              · omega
            · have hnt1 : ctx.pktVal x k1 0 ≠ 1 := by omega
              have hpd1 : (ctx.portDesc x k1 p1).2.1 = p1.1 := by unfold portDesc; rw [dif_neg hnt1, if_pos ht3]
              have hpd2 : (ctx.portDesc x k1 p2).2.1 = p2.1 := by unfold portDesc; rw [dif_neg hnt1, if_pos ht3]
              rw [hpd1] at hoff1; rw [hpd2] at hoff2; exact Fin.ext (by omega)
          rw [← hp12] at hp2_some
          have hp2' : ctx.memExtPort x k1 (vp2.1.1 % ctx.M_V) (hk_eq.symm ▸ castQ vp2.1 hv2 vp2.2) = some p1 := by
            rw [ctx.memExtPort_eq_of_eq hk_eq.symm]; exact hp2_some
          have hiq := ctx.memExtPort_inj x k1 (vp1.1.1 % ctx.M_V) (vp2.1.1 % ctx.M_V)
            (castQ vp1.1 hv1 vp1.2) (hk_eq.symm ▸ castQ vp2.1 hv2 vp2.2) p1 hp1_some hp2'
          have hq2val : (hk_eq.symm ▸ castQ vp2.1 hv2 vp2.2 : Fin (ctx.memVertDeg x k1 (vp2.1.1 % ctx.M_V))).1 = vp2.2.1 :=
            fin_cast_val (f := fun k => ctx.memVertDeg x k (vp2.1.1 % ctx.M_V)) hk_eq.symm (castQ vp2.1 hv2 vp2.2)
          have hdiv_eq : vp1.1.1 / ctx.M_V = vp2.1.1 / ctx.M_V := congrArg Fin.val hk_eq
          have hv_eq : vp1.1 = vp2.1 := Fin.ext (by
            have d1 := Nat.div_add_mod vp1.1.1 ctx.M_V; have d2 := Nat.div_add_mod vp2.1.1 ctx.M_V
            rw [hdiv_eq, hiq.1] at d1; omega)
          apply Subtype.ext
          cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
            dsimp at hv_eq; subst hv_eq
            exact congrArg (Sigma.mk v1) (Fin.ext (by rw [← hq2val]; exact hiq.2))
        have hle : S_all.card ≤ T.card := by
          rw [← Fintype.card_coe S_all, ← Fintype.card_coe T]
          exact Fintype.card_le_of_injective f hf_inj
        exact le_trans hle hTcard
      · -- Inactive bundle edge: only Range 4 killer vertex (k₀, off₀) can hit e (card ≤ 1 ≤ 2)
        have hcard1 : S_all.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun vp1 h1 vp2 h2 => ?_
          have huniq : ∀ vp ∈ S_all,
              vp.1.1 = ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + k₀.1 * ctx.M_W + off₀.1 ∧ vp.2.1 = 0 := by
            intro vp hvp
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
            by_cases hv1 : vp.1.1 < ctx.N_pkt * ctx.M_V
            · exfalso; exact hact (hr1_hit vp hv1 hvp).2.1
            · by_cases hv2 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
              · exfalso; simp only [vertWire, hv1, hv2, dite_false, dite_true] at hvp
                have heq := congrArg Fin.val (Sum.inl.inj hvp)
                have := (ctx.ePin_bounds (ctx.vPinK vp.1 hv2 hv1) (ctx.vPinP vp.1 hv2 hv1)).2; omega
              · by_cases hv3 : vp.1.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
                · exfalso; simp only [vertWire, hv1, hv2, hv3, dite_false, dite_true] at hvp
                  have heq := congrArg Fin.val (Sum.inl.inj hvp)
                  have := ctx.ePriv_lt_bound (ctx.vKillPrivK vp.1 hv3 hv2) (ctx.vKillPrivE vp.1 hv3 hv2)
                  omega
                · simp only [vertWire, hv1, hv2, hv3, dite_false] at hvp
                  have heq := congrArg Fin.val (Sum.inl.inj hvp)
                  rw [he_eq] at heq; dsimp [eBundle, vKillBundK, vKillBundOff] at heq
                  have heq' : (vp.1.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) / ctx.M_W * ctx.M_W +
                      (vp.1.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) % ctx.M_W = k₀.1 * ctx.M_W + off₀.1 := by omega
                  have hko := mul_add_inj (Nat.mod_lt _ hMW) off₀.2 heq'
                  have hdm := Nat.div_add_mod (vp.1.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) ctx.M_W
                  rw [hko.1, hko.2, mul_comm] at hdm
                  have hq2 : vp.2.1 < ctx.vertDeg x vp.1 := vp.2.2
                  have hdeg_le : ctx.vertDeg x vp.1 ≤ 1 := by
                    unfold vertDeg; rw [dif_neg hv1, dif_neg hv2, dif_neg hv3]; split_ifs <;> omega
                  omega
          have u1 := huniq vp1 h1; have u2 := huniq vp2 h2
          have hv_eq : vp1.1 = vp2.1 := Fin.ext (by omega)
          cases vp1 with | mk v1 q1 => cases vp2 with | mk v2 q2 =>
            dsimp at hv_eq u1 u2; subst hv_eq; exact congrArg (Sigma.mk v1) (Fin.ext (by omega))
        omega

private def cellEvalNet (x : Fin ctx.ℓ → Bool) : TensorNet (ZMod p) 0 where
  numVerts := ctx.V_tot
  numIntEdges := ctx.E_tot
  deg := ctx.vertDeg x
  wire := ctx.vertWire x
  int_deg_le_two := ctx.vertWire_int_deg_le_two x
  ext_deg_le_one := fun b => Fin.elim0 b
  table := ctx.vertTable x

private lemma cellEvalNet_isTrivalent (x : Fin ctx.ℓ → Bool) :
    (ctx.cellEvalNet x).isTrivalent :=
  ctx.vertDeg_le_three x

private lemma cellEvalNet_zero :
    (ctx.cellEvalNet (fun _ => false)).eval Fin.elim0 = 1 := by
  let x0 : Fin ctx.ℓ → Bool := fun _ => false
  have hpkt0 : ∀ (k : Fin ctx.N_pkt) (f : Fin 10), ctx.pktVal x0 k f = 0 := by
    intro k f; unfold pktVal pktBit bitsToNat; simp [x0]
  have hpriv0 : ∀ k e, ctx.privActive x0 k e = false := by
    intro k e; unfold privActive; simp [hpkt0]
  have hbund0 : ∀ k₀ off, ctx.bundleActive x0 k₀ off = false := by
    intro k₀ off; unfold bundleActive; simp [hpkt0]
  have hroute0 : ∀ k p', (ctx.portRoute x0 k p').2.1 = false := by
    intro k p'
    have hmi : ∀ k_att, ctx.matchInt x0 k p' k_att = false := fun k_att => by
      unfold matchInt; simp [hpkt0]
    have hmo : ∀ k_att, ctx.matchOut x0 k p' k_att = false := fun k_att => by
      unfold matchOut; simp [hpkt0]
    unfold portRoute
    have hfold : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
        (Fin.foldl m (fun acc (i : Fin m) =>
          let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          if ctx.matchInt x0 k p' k_att then
            let own := ctx.bundleOwner x0 k_att
            let off := (ctx.portDesc x0 k p').2.1 - ctx.pktVal x0 k_att 6
            (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
          else if ctx.matchOut x0 k p' k_att then
            let off := (ctx.portDesc x0 k p').2.1 - ctx.pktVal x0 k_att 6
            let zb := if h : off < ctx.w then ctx.pktBit x0 k_att 8 ⟨off, h⟩ else false
            (false, true, k_att, (ctx.ePin k p').1, zb)
          else acc)
          (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)).2.1 = false := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; rw [Fin.foldl_succ_last]; dsimp only
        rw [hmi, hmo]; simp only [Bool.false_eq_true, ite_false]; exact ih (by omega)
    exact hfold ctx.N_pkt le_rfl
  unfold TensorNet.eval
  rw [Fintype.sum_eq_single (fun _ : Fin (ctx.cellEvalNet x0).numIntEdges => false)]
  · apply Finset.prod_eq_one
    intro v _
    dsimp only [cellEvalNet]
    unfold vertTable
    split_ifs with h1 h2 h3 hp hb
    · unfold memVertTable
      by_cases hval : ctx.validBit x0 = true
      · rw [dif_pos hval, dif_neg (by rw [hpkt0]; omega), dif_neg (by rw [hpkt0]; omega)]
      · rw [dif_neg hval]
    · have hr := hroute0 (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)
      dsimp only [x0] at hr
      simp only [hr, Bool.and_false, Bool.false_eq_true, ite_false, vertWire, h1, h2, dite_false, dite_true, Sum.elim_inl]
      simp
    · rfl
    · simp only [vertWire, h1, h2, h3, dite_false, dite_true, Sum.elim_inl]; simp
    · rfl
    · simp only [vertWire, h1, h2, h3, dite_false, Sum.elim_inl]; simp
  · intro σ hne
    dsimp only [cellEvalNet] at σ hne ⊢
    have hex : ∃ e : Fin ctx.E_tot, σ e = true := by
      by_contra hall; push Not at hall
      apply hne; funext e; cases h : σ e
      · rfl
      · exact absurd h (hall e)
    obtain ⟨e, he⟩ := hex
    have hkill : ∃ v : Fin ctx.V_tot,
        ctx.vertTable x0 v (fun q => Sum.elim σ Fin.elim0 (ctx.vertWire x0 v q)) = 0 := by
      by_cases he1 : e.1 < ctx.N_pkt * ctx.M_E
      · have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
        let v : Fin ctx.V_tot := ⟨ctx.N_pkt * (ctx.M_V + ctx.M_ext) + e.1, by
          have : ctx.V_tot = ctx.N_pkt * (ctx.M_V + ctx.M_ext) + ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_W := by unfold V_tot; ring
          omega⟩
        refine ⟨v, ?_⟩
        have hnv1 : ¬ (v.1 < ctx.N_pkt * ctx.M_V) := by dsimp [v]; have : ctx.N_pkt * ctx.M_V ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega); omega
        have hnv2 : ¬ (v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)) := by dsimp [v]; omega
        have hv3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := by
          dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) = ctx.N_pkt * (ctx.M_V + ctx.M_ext) + ctx.N_pkt * ctx.M_E := by ring
          omega
        simp only [vertTable, vertWire, hnv1, hnv2, hv3, dite_false, dite_true, hpriv0, Bool.false_eq_true, Sum.elim_inl]
        have he_back : ctx.ePriv (ctx.vKillPrivK v hv3 hnv2) (ctx.vKillPrivE v hv3 hnv2) = e := by
          apply Fin.ext; dsimp [ePriv, vKillPrivK, vKillPrivE, v]
          have hsub : ctx.N_pkt * (ctx.M_V + ctx.M_ext) + e.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext) = e.1 := by omega
          rw [hsub, mul_comm]; exact Nat.div_add_mod e.1 ctx.M_E
        rw [he_back, he]; simp
      · by_cases he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext)
        · have hMext : 0 < ctx.M_ext := Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at he2; omega
          let idx := e.1 - ctx.N_pkt * ctx.M_E
          have hidx : idx < ctx.N_pkt * ctx.M_ext := by
            have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_ext := by ring
            omega
          let v : Fin ctx.V_tot := ⟨ctx.N_pkt * ctx.M_V + idx, by
            have : ctx.V_tot = ctx.N_pkt * ctx.M_V + ctx.N_pkt * ctx.M_ext + ctx.N_pkt * (ctx.M_E + ctx.M_W) := by unfold V_tot; ring
            omega⟩
          refine ⟨v, ?_⟩
          have hnv1 : ¬ (v.1 < ctx.N_pkt * ctx.M_V) := by dsimp [v]; omega
          have hv2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) := by
            dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext) = ctx.N_pkt * ctx.M_V + ctx.N_pkt * ctx.M_ext := by ring
            omega
          simp only [vertTable, vertWire, hnv1, hv2, dite_false, dite_true, hroute0, Bool.and_false, Bool.false_eq_true, ite_false, Sum.elim_inl]
          have he_back : ctx.ePin (ctx.vPinK v hv2 hnv1) (ctx.vPinP v hv2 hnv1) = e := by
            apply Fin.ext; dsimp [ePin, vPinK, vPinP, v]
            have hsub : ctx.N_pkt * ctx.M_V + idx - ctx.N_pkt * ctx.M_V = idx := by omega
            rw [hsub]; have hdm := Nat.div_add_mod idx ctx.M_ext; rw [mul_comm] at hdm; omega
          rw [he_back, he]; simp
        · have hMW : 0 < ctx.M_W := ctx.hMW1
          let idx := e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)
          have hidx : idx < ctx.N_pkt * ctx.M_W := by
            have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
            have := e.2; omega
          let v : Fin ctx.V_tot := ⟨ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + idx, by
            have : ctx.V_tot = ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + ctx.N_pkt * ctx.M_W := by unfold V_tot; ring
            omega⟩
          refine ⟨v, ?_⟩
          have hnv1 : ¬ (v.1 < ctx.N_pkt * ctx.M_V) := by
            dsimp [v]; have : ctx.N_pkt * ctx.M_V ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := Nat.mul_le_mul_left _ (by omega); omega
          have hnv2 : ¬ (v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)) := by
            dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext) ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := Nat.mul_le_mul_left _ (by omega); omega
          have hnv3 : ¬ (v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)) := by dsimp [v]; omega
          simp only [vertTable, vertWire, hnv1, hnv2, hnv3, dite_false, hbund0, Bool.false_eq_true, Sum.elim_inl]
          have he_back : ctx.eBundle (ctx.vKillBundK v hnv3) (ctx.vKillBundOff v hnv3) = e := by
            apply Fin.ext; dsimp [eBundle, vKillBundK, vKillBundOff, v]
            have hsub : ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + idx - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) = idx := by omega
            rw [hsub]; have hdm := Nat.div_add_mod idx ctx.M_W; rw [mul_comm] at hdm; omega
          rw [he_back, he]; simp
    obtain ⟨v, hv⟩ := hkill
    exact Finset.prod_eq_zero (Finset.mem_univ v) hv

/-! ## Section 3: Exact Multi-Cell Chunk Evaluation Identity -/

private def packPkts (pkts : Fin ctx.N_pkt → Fin 10 → BitVec ctx.w) : Fin ctx.ℓ → Bool :=
  fun idx =>
    if h : idx.1 < ctx.N_pkt * (10 * ctx.w) then
      let k := idx.1 / (10 * ctx.w)
      let rem := idx.1 % (10 * ctx.w)
      have hk : k < ctx.N_pkt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
      have hf : rem / ctx.w < 10 := Nat.div_lt_of_lt_mul (by
        have hmod : rem < 10 * ctx.w := Nat.mod_lt idx.1 (by have := ctx.hw; omega)
        rw [mul_comm]; exact hmod)
      (pkts ⟨k, hk⟩ ⟨rem / ctx.w, hf⟩).getLsbD (rem % ctx.w)
    else false

private def packList (L : List (Fin 10 → BitVec ctx.w)) : Fin ctx.ℓ → Bool :=
  ctx.packPkts (fun k => L.getD k.1 (fun _ => 0))

private def mkPkt (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (w8 : BitVec ctx.w) : Fin 10 → BitVec ctx.w :=
  fun f =>
    match f.1 with
    | 0 => BitVec.ofNat ctx.w a0
    | 1 => BitVec.ofNat ctx.w a1
    | 2 => BitVec.ofNat ctx.w a2
    | 3 => BitVec.ofNat ctx.w a3
    | 4 => BitVec.ofNat ctx.w a4
    | 5 => BitVec.ofNat ctx.w a5
    | 6 => BitVec.ofNat ctx.w a6
    | 7 => BitVec.ofNat ctx.w a7
    | 8 => w8
    | _ => 0

private lemma pktBit_packPkts (pkts : Fin ctx.N_pkt → Fin 10 → BitVec ctx.w)
    (k : Fin ctx.N_pkt) (f : Fin 10) (b : Fin ctx.w) :
    ctx.pktBit (ctx.packPkts pkts) k f b = (pkts k f).getLsbD b.1 := by
  unfold pktBit packPkts pktWire
  have hw0 : 0 < ctx.w := by have := ctx.hw; omega
  have h10w : 0 < 10 * ctx.w := by omega
  have hidx_eq : (10 * k.1 + f.1) * ctx.w + b.1 = (10 * ctx.w) * k.1 + (f.1 * ctx.w + b.1) := by ring
  have hrem_lt : f.1 * ctx.w + b.1 < 10 * ctx.w := by
    have : (f.1 + 1) * ctx.w ≤ 10 * ctx.w := Nat.mul_le_mul_right _ f.2
    rw [add_mul, one_mul] at this; have := b.2; omega
  have hlt : (10 * k.1 + f.1) * ctx.w + b.1 < ctx.N_pkt * (10 * ctx.w) := by
    have h1 : (k.1 + 1) * (10 * ctx.w) ≤ ctx.N_pkt * (10 * ctx.w) := Nat.mul_le_mul_right _ k.2
    have h2 : (10 * k.1 + f.1) * ctx.w + b.1 = k.1 * (10 * ctx.w) + (f.1 * ctx.w + b.1) := by ring
    rw [add_mul, one_mul] at h1; omega
  rw [dif_pos hlt]
  have hdiv : ((10 * k.1 + f.1) * ctx.w + b.1) / (10 * ctx.w) = k.1 := by
    rw [hidx_eq, Nat.mul_add_div h10w, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : ((10 * k.1 + f.1) * ctx.w + b.1) % (10 * ctx.w) = f.1 * ctx.w + b.1 := by
    rw [hidx_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hfdiv : (f.1 * ctx.w + b.1) / ctx.w = f.1 := by
    rw [mul_comm, Nat.mul_add_div hw0, Nat.div_eq_of_lt b.2, add_zero]
  have hfmod : (f.1 * ctx.w + b.1) % ctx.w = b.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  dsimp only
  have hk_eq : (⟨((10 * k.1 + f.1) * ctx.w + b.1) / (10 * ctx.w),
      Nat.div_lt_of_lt_mul (by rw [mul_comm (10 * ctx.w) ctx.N_pkt]; exact hlt)⟩ : Fin ctx.N_pkt) = k := Fin.ext hdiv
  have hf_eq : (⟨(((10 * k.1 + f.1) * ctx.w + b.1) % (10 * ctx.w)) / ctx.w,
      Nat.div_lt_of_lt_mul (by
        have hmod2 : ((10 * k.1 + f.1) * ctx.w + b.1) % (10 * ctx.w) < 10 * ctx.w := Nat.mod_lt _ h10w
        rw [mul_comm ctx.w 10]; exact hmod2)⟩ : Fin 10) = f := by
    apply Fin.ext; dsimp only; rw [hmod, hfdiv]
  rw [hk_eq, hf_eq, hmod, hfmod]

private lemma pktVal_packPkts (pkts : Fin ctx.N_pkt → Fin 10 → BitVec ctx.w)
    (k : Fin ctx.N_pkt) (f : Fin 10) :
    ctx.pktVal (ctx.packPkts pkts) k f = (pkts k f).toNat := by
  unfold pktVal
  have hbit : (fun b : Fin ctx.w => ctx.pktBit (ctx.packPkts pkts) k f b) =
      fun b : Fin ctx.w => (pkts k f).toNat.testBit b.1 := by
    funext b; rw [ctx.pktBit_packPkts]; rfl
  rw [hbit]
  exact bitsToNat_testBit ctx.w (pkts k f).toNat (pkts k f).isLt

private lemma pktBit_packList (L : List (Fin 10 → BitVec ctx.w))
    (k : Fin ctx.N_pkt) (f : Fin 10) (b : Fin ctx.w) :
    ctx.pktBit (ctx.packList L) k f b = (L.getD k.1 (fun _ => 0) f).getLsbD b.1 :=
  ctx.pktBit_packPkts _ k f b

private lemma pktVal_packList (L : List (Fin 10 → BitVec ctx.w))
    (k : Fin ctx.N_pkt) (f : Fin 10) :
    ctx.pktVal (ctx.packList L) k f = (L.getD k.1 (fun _ => 0) f).toNat :=
  ctx.pktVal_packPkts _ k f

private lemma getLsbD_ofNat_bitsToNat {m : ℕ} (b : Fin m → Bool) (hm : m ≤ ctx.w) (j : Fin m) :
    (BitVec.ofNat ctx.w (bitsToNat b)).getLsbD j.1 = b j := by
  have htest : (BitVec.ofNat ctx.w (bitsToNat b)).getLsbD j.1 = (bitsToNat b).testBit j.1 := by
    rw [BitVec.getLsbD_ofNat]; simp [lt_of_lt_of_le j.2 hm]
  rw [htest]
  have huniq : bitsToNat (fun i : Fin m => (bitsToNat b).testBit i.1) = bitsToNat b :=
    bitsToNat_testBit m (bitsToNat b) (bitsToNat_lt b)
  exact (bitsToNat_eq_iff _ _).mp huniq j

private lemma ofNat_toNat_of_lt (a : ℕ) (ha : a < 2 ^ ctx.w) :
    (BitVec.ofNat ctx.w a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private lemma six_lt_two_pow_w : 6 < 2 ^ ctx.w := by
  have h1 : 2 ^ 4 ≤ 2 ^ ctx.w := Nat.pow_le_pow_right (by norm_num) ctx.hw
  omega

private lemma flatten_getElem_of_pos {α : Type*} (L : List (List α))
    (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (L[i]).length) :
    ∃ hlt : (L.take i).flatten.length + j < L.flatten.length,
      L.flatten[(L.take i).flatten.length + j]'hlt = (L[i])[j] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.flatten_nil, List.length_nil, zero_add,
        List.flatten_cons, List.getElem_cons_zero] at hj ⊢
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left hj]
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ] at hj
      obtain ⟨hlt, heq⟩ := ih i (by omega) hj
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ]
      refine ⟨by omega, ?_⟩
      simp only [add_assoc]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact heq

private lemma exists_pos_of_lt_flatten {α : Type*} (L : List (List α)) (pos : ℕ) (hpos : pos < L.flatten.length) :
    ∃ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (L[i]).length),
      pos = (L.take i).flatten.length + j ∧ L.flatten[pos]'hpos = (L[i])[j] := by
  induction L generalizing pos with
  | nil => simp at hpos
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append] at hpos
    by_cases hlt : pos < hd.length
    · refine ⟨0, by simp, pos, hlt, by simp, ?_⟩
      simp only [List.flatten_cons, List.getElem_cons_zero]
      exact List.getElem_append_left hlt
    · obtain ⟨i, hi, j, hj, hpeq, hget⟩ := ih (pos - hd.length) (by omega)
      refine ⟨i + 1, by simp; omega, j, by simpa using hj, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]; omega
      · simp only [List.flatten_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        exact hget

private lemma flatten_pos_inj {α : Type*} (L : List (List α))
    {i₁ i₂ : ℕ} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (L[i₁]).length) (hj₂ : j₂ < (L[i₂]).length)
    (heq : (L.take i₁).flatten.length + j₁ = (L.take i₂).flatten.length + j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hstep : ∀ (a b : ℕ) (hab : a < b) (hb : b < L.length),
      (L.take a).flatten.length + (L[a]'(by omega)).length ≤ (L.take b).flatten.length := by
    intro a b hab hb
    have hsplit : L.take b = L.take a ++ (L[a]'(by omega) :: (L.drop (a + 1)).take (b - (a + 1))) := by
      have h1 : L.take b = L.take (a + 1) ++ (L.drop (a + 1)).take (b - (a + 1)) := by
        rw [← List.take_append_drop (a + 1) (L.take b), List.take_take, min_eq_left (by omega)]
        congr 1; rw [List.drop_take]
      rw [h1, List.take_succ_eq_append_getElem (by omega), List.append_assoc, List.singleton_append]
    rw [hsplit, List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
    omega
  by_cases h12 : i₁ < i₂
  · have := hstep i₁ i₂ h12 hi₂; omega
  · by_cases h21 : i₂ < i₁
    · have := hstep i₂ i₁ h21 hi₁; omega
    · have hieq : i₁ = i₂ := by omega
      subst hieq; exact ⟨rfl, by omega⟩

private lemma portRoute_eq_int (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext)
    (k₀ : Fin ctx.N_pkt) (off : ℕ)
    (hex : ∃ k_att : Fin ctx.N_pkt, ctx.matchInt x k p' k_att = true)
    (hallI : ∀ k_att : Fin ctx.N_pkt, ctx.matchInt x k p' k_att = true →
      (ctx.bundleOwner x k_att).2.1 = k₀ ∧ (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6 = off)
    (hnoO : ∀ k_att : Fin ctx.N_pkt, ctx.matchOut x k p' k_att = false) :
    (ctx.portRoute x k p').1 = true ∧
    (ctx.portRoute x k p').2.1 = false ∧
    (ctx.portRoute x k p').2.2.2.1 = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + k₀.1 * ctx.M_W + off := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      (∃ i : Fin m, ctx.matchInt x k p' ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = true) →
        let r := Fin.foldl m
          (fun acc (i : Fin m) =>
            let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
            if ctx.matchInt x k p' k_att then
              let own := ctx.bundleOwner x k_att
              let off' := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off', false)
            else if ctx.matchOut x k p' k_att then
              let off' := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              let zb := if h : off' < ctx.w then ctx.pktBit x k_att 8 ⟨off', h⟩ else false
              (false, true, k_att, (ctx.ePin k p').1, zb)
            else acc)
          (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)
        r.1 = true ∧ r.2.1 = false ∧
        r.2.2.2.1 = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + k₀.1 * ctx.M_W + off := by
    intro m
    induction m with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro hm ⟨i, hi⟩
      dsimp only
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      by_cases hI : ctx.matchInt x k p' ⟨m, hm⟩ = true
      · rw [if_pos hI]
        obtain ⟨hk0, hoff⟩ := hallI ⟨m, hm⟩ hI
        exact ⟨rfl, rfl, by rw [hk0, hoff]⟩
      · rw [if_neg hI, if_neg (by rw [hnoO]; decide)]
        have hi_lt : i.1 < m := by
          by_contra hge
          have heq : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin ctx.N_pkt) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hi; exact hI hi
        exact ih (by omega) ⟨⟨i.1, hi_lt⟩, hi⟩
  obtain ⟨k_att, hka⟩ := hex
  exact hgen ctx.N_pkt le_rfl ⟨k_att, hka⟩

private lemma portRoute_eq_out (x : Fin ctx.ℓ → Bool) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext)
    (zb : Bool)
    (hex : ∃ k_att : Fin ctx.N_pkt, ctx.matchOut x k p' k_att = true)
    (hallO : ∀ k_att : Fin ctx.N_pkt, ctx.matchOut x k p' k_att = true →
      (if h : (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6 < ctx.w
       then ctx.pktBit x k_att 8 ⟨(ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6, h⟩ else false) = zb)
    (hnoI : ∀ k_att : Fin ctx.N_pkt, ctx.matchInt x k p' k_att = false) :
    (ctx.portRoute x k p').1 = false ∧
    (ctx.portRoute x k p').2.1 = true ∧
    (ctx.portRoute x k p').2.2.2.1 = (ctx.ePin k p').1 ∧
    (ctx.portRoute x k p').2.2.2.2 = zb := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      (∃ i : Fin m, ctx.matchOut x k p' ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = true) →
        let r := Fin.foldl m
          (fun acc (i : Fin m) =>
            let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
            if ctx.matchInt x k p' k_att then
              let own := ctx.bundleOwner x k_att
              let off' := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off', false)
            else if ctx.matchOut x k p' k_att then
              let off' := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
              let zb' := if h : off' < ctx.w then ctx.pktBit x k_att 8 ⟨off', h⟩ else false
              (false, true, k_att, (ctx.ePin k p').1, zb')
            else acc)
          (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)
        r.1 = false ∧ r.2.1 = true ∧ r.2.2.2.1 = (ctx.ePin k p').1 ∧ r.2.2.2.2 = zb := by
    intro m
    induction m with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro hm ⟨i, hi⟩
      dsimp only
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by rw [hnoI]; decide)]
      by_cases hO : ctx.matchOut x k p' ⟨m, hm⟩ = true
      · rw [if_pos hO]
        exact ⟨rfl, rfl, rfl, hallO ⟨m, hm⟩ hO⟩
      · rw [if_neg hO]
        have hi_lt : i.1 < m := by
          by_contra hge
          have heq : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin ctx.N_pkt) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hi; exact hO hi
        exact ih (by omega) ⟨⟨i.1, hi_lt⟩, hi⟩
  obtain ⟨k_att, hka⟩ := hex
  exact hgen ctx.N_pkt le_rfl ⟨k_att, hka⟩

/-- Structured context for a valid multi-cell chunk input. -/
private structure ChunkData where
  D : ℕ → BitVec ctx.w
  numOuter : ℕ
  outerW : Fin numOuter → ℕ
  ζ : (b : Fin numOuter) → Fin (outerW b) → Bool
  m : ℕ
  cellId : Fin m → ℕ
  nO : Fin m → ℕ
  nA : Fin m → ℕ
  nI : Fin m → ℕ
  nT : Fin m → ℕ
  origs : (r : Fin m) → Fin (nO r) → Fin ctx.H × (Fin ctx.μ → Bool)
  auxs : (r : Fin m) → Fin (nA r) → Fin ctx.numAuxTypes
  intW : (r : Fin m) → Fin (nI r) → ℕ
  att : (r : Fin m) → Fin (nT r) → Fin 7 → ℕ
  origWire : (r : Fin m) → (q : Fin (nO r)) → Fin (ctx.localDeg (origs r q).1) →
    (Σ b : Fin (nI r), Fin (intW r b)) ⊕ (Σ b : Fin numOuter, Fin (outerW b))
  auxWire : (r : Fin m) → (a : Fin (nA r)) → Fin (ctx.auxArity (auxs r a)) →
    (Σ b : Fin (nI r), Fin (intW r b)) ⊕ (Σ b : Fin numOuter, Fin (outerW b))
  hcell_inj : Function.Injective cellId
  hcell_lt : ∀ r : Fin m, cellId r < 2 ^ ctx.w
  houter_lt : ∀ b : Fin numOuter, outerW b < 2 ^ ctx.w
  hcells : ∀ r : Fin m,
    nO r < 2 ^ ctx.w ∧ nA r < 2 ^ ctx.w ∧ nI r < 2 ^ ctx.w ∧ nT r < 2 ^ ctx.w ∧
    (∀ b : Fin (nI r), intW r b ≤ ctx.M_W) ∧
    (∀ b : Fin (nI r),
      (Finset.univ.filter fun j : Fin (nT r) => att r j 5 = 0 ∧ att r j 6 = b.1).card ≤ 2) ∧
    (∀ j : Fin (nT r),
      att r j 0 ≤ 1 ∧
      (att r j 0 = 0 → att r j 1 < nO r ∧ att r j 2 < ctx.numEdges ∧ att r j 3 ≤ 1) ∧
      (att r j 0 = 1 → att r j 1 < nA r) ∧
      att r j 5 ≤ 1 ∧
      (att r j 5 = 0 → att r j 6 < nI r) ∧
      (att r j 5 = 1 → att r j 6 < numOuter) ∧
      (att r j 4 + (if h : att r j 5 = 1 ∧ att r j 6 < numOuter
        then outerW ⟨att r j 6, h.2⟩ else ctx.M_W) < 2 ^ ctx.w)) ∧
    (∀ (q : Fin (nO r)) (p' : Fin (ctx.localDeg (origs r q).1)),
      let info := ctx.localPort (origs r q).1 p'
      ∃ j : Fin (nT r),
        att r j 0 = 0 ∧ att r j 1 = q.1 ∧ att r j 2 = info.1.1 ∧
        att r j 3 = (if info.2.2 then 1 else 0) ∧ att r j 4 ≤ info.2.1.1 ∧
        match origWire r q p' with
        | Sum.inl ⟨b, off⟩ => att r j 5 = 0 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1
        | Sum.inr ⟨b, off⟩ => att r j 5 = 1 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1) ∧
    (∀ (q : Fin (nO r)) (p' : Fin (ctx.localDeg (origs r q).1)) (j : Fin (nT r)),
      let info := ctx.localPort (origs r q).1 p'
      att r j 0 = 0 → att r j 1 = q.1 → att r j 2 = info.1.1 →
      att r j 3 = (if info.2.2 then 1 else 0) → ∀ (hlo : att r j 4 ≤ info.2.1.1),
      (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
         (hhi : info.2.1.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
        origWire r q p' = Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
         (hhi : info.2.1.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
        origWire r q p' = Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩)) ∧
    (∀ (a : Fin (nA r)) (p' : Fin (ctx.auxArity (auxs r a))),
      ∃ j : Fin (nT r),
        att r j 0 = 1 ∧ att r j 1 = a.1 ∧ att r j 4 ≤ p'.1 ∧
        match auxWire r a p' with
        | Sum.inl ⟨b, off⟩ => att r j 5 = 0 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1
        | Sum.inr ⟨b, off⟩ => att r j 5 = 1 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1) ∧
    (∀ (a : Fin (nA r)) (p' : Fin (ctx.auxArity (auxs r a))) (j : Fin (nT r)),
      att r j 0 = 1 → att r j 1 = a.1 → ∀ (hlo : att r j 4 ≤ p'.1),
      (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
         (hhi : p'.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
        auxWire r a p' = Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
         (hhi : p'.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
        auxWire r a p' = Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩))

namespace ChunkData

variable {ctx : CECtx p} (cd : ctx.ChunkData)

private def origEntry (r : Fin cd.m) (q : Fin (cd.nO r)) : List (Fin 10 → BitVec ctx.w) :=
  let vx := cd.origs r q
  let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * ctx.S < ctx.R)
  ctx.mkPkt 1 (cd.cellId r) q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 ::
    if hasD then
      List.ofFn fun row : Fin ctx.S =>
        ctx.mkPkt 2 0 0 0 0 0 0 0
          (if bitsToNat vx.2 * ctx.S + row.1 < ctx.R then cd.D (bitsToNat vx.2 * ctx.S + row.1) else 0)
    else []

private def attEntry (r : Fin cd.m) (j : Fin (cd.nT r)) : List (Fin 10 → BitVec ctx.w) :=
  if cd.att r j 5 = 0 then
    let b := cd.att r j 6
    let iw := if hb : b < cd.nI r then cd.intW r ⟨b, hb⟩ else 0
    [ctx.mkPkt 4 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
      (cd.att r j 3) (cd.att r j 4) b (BitVec.ofNat ctx.w iw)]
  else
    let b := cd.att r j 6
    let aw := if hb : b < cd.numOuter then cd.outerW ⟨b, hb⟩ else 0
    let numSub := (aw + ctx.w - 1) / ctx.w
    List.ofFn fun s : Fin numSub =>
      let subLen := min ctx.w (aw - s.1 * ctx.w)
      let ζWord : BitVec ctx.w := BitVec.ofNat ctx.w
        (∑ off : Fin subLen,
          if hb : b < cd.numOuter then
            if hoff : s.1 * ctx.w + off.1 < cd.outerW ⟨b, hb⟩ then
              if cd.ζ ⟨b, hb⟩ ⟨s.1 * ctx.w + off.1, hoff⟩ then 2 ^ off.1 else 0
            else 0
          else 0)
      ctx.mkPkt 5 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
        (cd.att r j 3) (cd.att r j 4 + s.1 * ctx.w) subLen ζWord

private def secOrig (r : Fin cd.m) : List (Fin 10 → BitVec ctx.w) :=
  (List.ofFn (cd.origEntry r)).flatten

private def secAux (r : Fin cd.m) : List (Fin 10 → BitVec ctx.w) :=
  List.ofFn fun a : Fin (cd.nA r) => ctx.mkPkt 3 (cd.cellId r) a.1 (cd.auxs r a).1 0 0 0 0 0

private def secInt (r : Fin cd.m) : List (Fin 10 → BitVec ctx.w) :=
  List.ofFn fun b : Fin (cd.nI r) => ctx.mkPkt 6 (cd.cellId r) b.1 (cd.intW r b) 0 0 0 0 0

private def secAtt (r : Fin cd.m) : List (Fin 10 → BitVec ctx.w) :=
  (List.ofFn (cd.attEntry r)).flatten

private def cellPkts (r : Fin cd.m) : List (Fin 10 → BitVec ctx.w) :=
  cd.secOrig r ++ cd.secAux r ++ cd.secInt r ++ cd.secAtt r

private abbrev allPkts : List (Fin 10 → BitVec ctx.w) :=
  (List.ofFn cd.cellPkts).flatten

private abbrev x : Fin ctx.ℓ → Bool := ctx.packList cd.allPkts

private abbrev cellOff (r : Fin cd.m) : ℕ :=
  ((List.ofFn cd.cellPkts).take r.1).flatten.length

private def origPos (r : Fin cd.m) (q : Fin (cd.nO r)) : ℕ :=
  cd.cellOff r + ((List.ofFn (cd.origEntry r)).take q.1).flatten.length

private def auxPos (r : Fin cd.m) (a : Fin (cd.nA r)) : ℕ :=
  cd.cellOff r + (cd.secOrig r).length + a.1

private def intPos (r : Fin cd.m) (b : Fin (cd.nI r)) : ℕ :=
  cd.cellOff r + (cd.secOrig r).length + (cd.secAux r).length + b.1

private def attPos (r : Fin cd.m) (j : Fin (cd.nT r)) (s : ℕ) : ℕ :=
  cd.cellOff r + (cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length +
    ((List.ofFn (cd.attEntry r)).take j.1).flatten.length + s

private lemma origPos_spec (r : Fin cd.m) (q : Fin (cd.nO r)) :
    ∃ hlt : cd.origPos r q < cd.allPkts.length,
      cd.allPkts[cd.origPos r q]'hlt =
        let vx := cd.origs r q
        let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * ctx.S < ctx.R)
        ctx.mkPkt 1 (cd.cellId r) q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 := by
  have h0 : 0 < (cd.origEntry r q).length := by unfold origEntry; simp
  obtain ⟨h1, hg1⟩ := flatten_getElem_of_pos (List.ofFn (cd.origEntry r)) q.1 (by simp) 0 (by simpa using h0)
  have h2 : ((List.ofFn (cd.origEntry r)).take q.1).flatten.length < (cd.cellPkts r).length := by
    unfold cellPkts secOrig at *; simp only [List.length_append]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    ((List.ofFn (cd.origEntry r)).take q.1).flatten.length (by simpa using h2)
  refine ⟨h3, ?_⟩
  change cd.allPkts[cd.cellOff r + ((List.ofFn (cd.origEntry r)).take q.1).flatten.length]'h3 = _
  rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_left (by simp only [List.length_append, secOrig]; omega),
      List.getElem_append_left (by simp only [List.length_append, secOrig]; omega),
      List.getElem_append_left (by exact h1)]
  simpa [secOrig, origEntry] using hg1

private lemma origDataPos_spec (r : Fin cd.m) (q : Fin (cd.nO r))
    (hd : (cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R) (row : Fin ctx.S) :
    ∃ hlt : cd.origPos r q + 1 + row.1 < cd.allPkts.length,
      cd.allPkts[cd.origPos r q + 1 + row.1]'hlt =
        ctx.mkPkt 2 0 0 0 0 0 0 0
          (if bitsToNat (cd.origs r q).2 * ctx.S + row.1 < ctx.R
           then cd.D (bitsToNat (cd.origs r q).2 * ctx.S + row.1) else 0) := by
  have hdec : decide ((cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R) = true :=
    decide_eq_true hd
  have h0 : 1 + row.1 < (cd.origEntry r q).length := by
    unfold origEntry; simp only [hdec, ite_true, List.length_cons, List.length_ofFn]; have := row.2; omega
  obtain ⟨h1, hg1⟩ := flatten_getElem_of_pos (List.ofFn (cd.origEntry r)) q.1 (by simp) (1 + row.1) (by simpa using h0)
  have h2 : ((List.ofFn (cd.origEntry r)).take q.1).flatten.length + (1 + row.1) < (cd.cellPkts r).length := by
    unfold cellPkts secOrig at *; simp only [List.length_append]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    (((List.ofFn (cd.origEntry r)).take q.1).flatten.length + (1 + row.1)) (by simpa using h2)
  have heq_pos : cd.origPos r q + 1 + row.1 =
      cd.cellOff r + (((List.ofFn (cd.origEntry r)).take q.1).flatten.length + (1 + row.1)) := by
    unfold origPos; omega
  refine ⟨by rw [heq_pos]; exact h3, ?_⟩
  simp only [heq_pos]
  rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_left (by simp only [List.length_append, secOrig]; omega),
      List.getElem_append_left (by simp only [List.length_append, secOrig]; omega)]
  unfold secOrig
  rw [List.getElem_append_left h1]
  have hg1' : (List.ofFn (cd.origEntry r)).flatten[((List.ofFn (cd.origEntry r)).take q.1).flatten.length + (1 + row.1)]'h1 =
      (cd.origEntry r q)[1 + row.1]'h0 := by simpa using hg1
  rw [hg1']
  unfold origEntry; simp only [hdec, ite_true]
  simp only [show 1 + row.1 = row.1 + 1 by omega, List.getElem_cons_succ, List.getElem_ofFn]

private lemma auxPos_spec (r : Fin cd.m) (a : Fin (cd.nA r)) :
    ∃ hlt : cd.auxPos r a < cd.allPkts.length,
      cd.allPkts[cd.auxPos r a]'hlt = ctx.mkPkt 3 (cd.cellId r) a.1 (cd.auxs r a).1 0 0 0 0 0 := by
  have h2 : (cd.secOrig r).length + a.1 < (cd.cellPkts r).length := by
    unfold cellPkts secAux; simp only [List.length_append, List.length_ofFn]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    ((cd.secOrig r).length + a.1) (by simpa using h2)
  have heq : cd.auxPos r a = cd.cellOff r + ((cd.secOrig r).length + a.1) := by unfold auxPos; omega
  refine ⟨by rw [heq]; exact h3, ?_⟩
  simp only [heq]; rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_left (by simp only [List.length_append, secAux, List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_append, secAux, List.length_ofFn]; omega),
      List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, secAux, List.getElem_ofFn]

private lemma intPos_spec (r : Fin cd.m) (b : Fin (cd.nI r)) :
    ∃ hlt : cd.intPos r b < cd.allPkts.length,
      cd.allPkts[cd.intPos r b]'hlt = ctx.mkPkt 6 (cd.cellId r) b.1 (cd.intW r b) 0 0 0 0 0 := by
  have h2 : (cd.secOrig r).length + (cd.secAux r).length + b.1 < (cd.cellPkts r).length := by
    unfold cellPkts secInt; simp only [List.length_append, List.length_ofFn]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    ((cd.secOrig r).length + (cd.secAux r).length + b.1) (by simpa using h2)
  have heq : cd.intPos r b = cd.cellOff r + ((cd.secOrig r).length + (cd.secAux r).length + b.1) := by
    unfold intPos; omega
  refine ⟨by rw [heq]; exact h3, ?_⟩
  simp only [heq]; rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_left (by simp only [List.length_append, secInt, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left, secInt, List.getElem_ofFn]

private lemma attPos4_spec (r : Fin cd.m) (j : Fin (cd.nT r)) (h5 : cd.att r j 5 = 0) :
    ∃ hlt : cd.attPos r j 0 < cd.allPkts.length,
      cd.allPkts[cd.attPos r j 0]'hlt =
        let b := cd.att r j 6
        let iw := if hb : b < cd.nI r then cd.intW r ⟨b, hb⟩ else 0
        ctx.mkPkt 4 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
          (cd.att r j 3) (cd.att r j 4) b (BitVec.ofNat ctx.w iw) := by
  have h0 : 0 < (cd.attEntry r j).length := by unfold attEntry; rw [if_pos h5]; simp
  obtain ⟨h1, hg1⟩ := flatten_getElem_of_pos (List.ofFn (cd.attEntry r)) j.1 (by simp) 0 (by simpa using h0)
  have h2 : (cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length +
      ((List.ofFn (cd.attEntry r)).take j.1).flatten.length < (cd.cellPkts r).length := by
    unfold cellPkts secAtt at *; simp only [List.length_append]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    ((cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length +
      ((List.ofFn (cd.attEntry r)).take j.1).flatten.length) (by simpa using h2)
  have heq : cd.attPos r j 0 = cd.cellOff r + ((cd.secOrig r).length + (cd.secAux r).length +
      (cd.secInt r).length + ((List.ofFn (cd.attEntry r)).take j.1).flatten.length) := by
    unfold attPos; omega
  refine ⟨by rw [heq]; exact h3, ?_⟩
  simp only [heq]; rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left]
  simp only [add_zero] at h1 hg1
  have hg1' : (cd.secAtt r)[((List.ofFn (cd.attEntry r)).take j.1).flatten.length]'h1 =
      (cd.attEntry r j)[0]'h0 := by simpa [secAtt] using hg1
  exact hg1'.trans (by simp only [attEntry, if_pos h5]; rfl)

private lemma attPos5_spec (r : Fin cd.m) (j : Fin (cd.nT r)) (h5 : cd.att r j 5 ≠ 0)
    (b : Fin cd.numOuter) (hb : cd.att r j 6 = b.1)
    (s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w)) :
    ∃ hlt : cd.attPos r j s.1 < cd.allPkts.length,
      cd.allPkts[cd.attPos r j s.1]'hlt =
        let subLen := min ctx.w (cd.outerW b - s.1 * ctx.w)
        let ζWord : BitVec ctx.w := BitVec.ofNat ctx.w
          (∑ off : Fin subLen,
            if hoff : s.1 * ctx.w + off.1 < cd.outerW b then
              if cd.ζ b ⟨s.1 * ctx.w + off.1, hoff⟩ then 2 ^ off.1 else 0
            else 0)
        ctx.mkPkt 5 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
          (cd.att r j 3) (cd.att r j 4 + s.1 * ctx.w) subLen ζWord := by
  have hblt : cd.att r j 6 < cd.numOuter := by rw [hb]; exact b.2
  have hbe : (⟨cd.att r j 6, hblt⟩ : Fin cd.numOuter) = b := Fin.ext hb
  have h0 : s.1 < (cd.attEntry r j).length := by
    unfold attEntry; rw [if_neg h5]; simp only [dif_pos hblt, hbe, List.length_ofFn]; exact s.2
  obtain ⟨h1, hg1⟩ := flatten_getElem_of_pos (List.ofFn (cd.attEntry r)) j.1 (by simp) s.1 (by simpa using h0)
  have h2 : (cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length +
      (((List.ofFn (cd.attEntry r)).take j.1).flatten.length + s.1) < (cd.cellPkts r).length := by
    unfold cellPkts secAtt at *; simp only [List.length_append]; omega
  obtain ⟨h3, hg3⟩ := flatten_getElem_of_pos (List.ofFn cd.cellPkts) r.1 (by simp)
    ((cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length +
      (((List.ofFn (cd.attEntry r)).take j.1).flatten.length + s.1)) (by simpa using h2)
  have heq : cd.attPos r j s.1 = cd.cellOff r + ((cd.secOrig r).length + (cd.secAux r).length +
      (cd.secInt r).length + (((List.ofFn (cd.attEntry r)).take j.1).flatten.length + s.1)) := by
    unfold attPos; omega
  refine ⟨by rw [heq]; exact h3, ?_⟩
  simp only [heq]; rw [hg3]
  simp only [List.getElem_ofFn, Fin.eta, cellPkts]
  rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left]
  have hg1' : (cd.secAtt r)[((List.ofFn (cd.attEntry r)).take j.1).flatten.length + s.1]'h1 =
      (cd.attEntry r j)[s.1]'h0 := by simpa [secAtt] using hg1
  exact hg1'.trans (by
    simp only [attEntry, if_neg h5, dif_pos hblt, List.getElem_ofFn, Fin.val_cast]
    cases hbe
    congr 1; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun off => if hoff : s.1 * ctx.w + off < cd.outerW ⟨cd.att r j 6, hblt⟩ then if cd.ζ ⟨cd.att r j 6, hblt⟩ ⟨s.1 * ctx.w + off, hoff⟩ = true then 2 ^ off else 0 else 0),
        Fin.sum_univ_eq_sum_range (fun off => if hoff : s.1 * ctx.w + off < cd.outerW ⟨cd.att r j 6, hblt⟩ then if cd.ζ ⟨cd.att r j 6, hblt⟩ ⟨s.1 * ctx.w + off, hoff⟩ = true then 2 ^ off else 0 else 0)]
    congr 1; simp [hblt])

/-- Exhaustive classification of every packet index `pos < cd.allPkts.length`. -/
private lemma classify_pkt (pos : ℕ) (hpos : pos < cd.allPkts.length) :
    (∃ (r : Fin cd.m) (q : Fin (cd.nO r)), pos = cd.origPos r q) ∨
    (∃ (r : Fin cd.m) (q : Fin (cd.nO r)) (_hd : (cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R)
       (row : Fin ctx.S), pos = cd.origPos r q + 1 + row.1) ∨
    (∃ (r : Fin cd.m) (a : Fin (cd.nA r)), pos = cd.auxPos r a) ∨
    (∃ (r : Fin cd.m) (b : Fin (cd.nI r)), pos = cd.intPos r b) ∨
    (∃ (r : Fin cd.m) (j : Fin (cd.nT r)) (_h5 : cd.att r j 5 = 0), pos = cd.attPos r j 0) ∨
    (∃ (r : Fin cd.m) (j : Fin (cd.nT r)) (_h5 : cd.att r j 5 ≠ 0) (b : Fin cd.numOuter)
       (_hb : cd.att r j 6 = b.1) (s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w)), pos = cd.attPos r j s.1) := by
  obtain ⟨r_n, hr_lt, loc, hloc_lt, hpos_eq, _⟩ := exists_pos_of_lt_flatten (List.ofFn cd.cellPkts) pos hpos
  simp only [List.length_ofFn] at hr_lt
  let r : Fin cd.m := ⟨r_n, hr_lt⟩
  simp only [List.getElem_ofFn] at hloc_lt
  change loc < (cd.cellPkts r).length at hloc_lt
  have hco : pos = cd.cellOff r + loc := hpos_eq
  by_cases h1 : loc < (cd.secOrig r).length
  · obtain ⟨q_n, hq_lt, j_o, hj_lt, hloc_o, _⟩ := exists_pos_of_lt_flatten (List.ofFn (cd.origEntry r)) loc h1
    simp only [List.length_ofFn] at hq_lt
    let q : Fin (cd.nO r) := ⟨q_n, hq_lt⟩
    simp only [List.getElem_ofFn] at hj_lt
    change j_o < (cd.origEntry r q).length at hj_lt
    cases j_o with
    | zero =>
      left; exact ⟨r, q, by unfold origPos; dsimp only [q] at hloc_o ⊢; omega⟩
    | succ j_o =>
      right; left
      unfold origEntry at hj_lt
      by_cases hd : (cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R
      · simp only [decide_eq_true hd, ite_true, List.length_cons, List.length_ofFn] at hj_lt
        exact ⟨r, q, hd, ⟨j_o, by omega⟩, by unfold origPos; dsimp only [q] at hloc_o ⊢; omega⟩
      · simp only [decide_eq_false hd, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil] at hj_lt
        omega
  · by_cases h2 : loc < (cd.secOrig r).length + (cd.secAux r).length
    · right; right; left
      have ha : loc - (cd.secOrig r).length < cd.nA r := by unfold secAux at h2; simp only [List.length_ofFn] at h2; omega
      exact ⟨r, ⟨loc - (cd.secOrig r).length, ha⟩, by unfold auxPos; dsimp only; omega⟩
    · by_cases h3 : loc < (cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length
      · right; right; right; left
        have hb : loc - ((cd.secOrig r).length + (cd.secAux r).length) < cd.nI r := by
          unfold secInt at h3; simp only [List.length_ofFn] at h3; omega
        exact ⟨r, ⟨loc - ((cd.secOrig r).length + (cd.secAux r).length), hb⟩, by unfold intPos; dsimp only; omega⟩
      · have h4 : loc - ((cd.secOrig r).length + (cd.secAux r).length + (cd.secInt r).length) < (cd.secAtt r).length := by
          unfold cellPkts at hloc_lt; simp only [List.length_append] at hloc_lt; omega
        obtain ⟨j_n, hj_lt, s_n, hs_lt, hloc_a, _⟩ := exists_pos_of_lt_flatten (List.ofFn (cd.attEntry r)) _ h4
        simp only [List.length_ofFn] at hj_lt
        let j : Fin (cd.nT r) := ⟨j_n, hj_lt⟩
        simp only [List.getElem_ofFn] at hs_lt
        change s_n < (cd.attEntry r j).length at hs_lt
        by_cases h5 : cd.att r j 5 = 0
        · right; right; right; right; left
          unfold attEntry at hs_lt; rw [if_pos h5] at hs_lt; simp at hs_lt
          exact ⟨r, j, h5, by unfold attPos; dsimp only [j] at hloc_a ⊢; omega⟩
        · right; right; right; right; right
          have h5_1 : cd.att r j 5 = 1 := by
            have := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.1; omega
          have hb_lt : cd.att r j 6 < cd.numOuter := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.2.1 h5_1
          let b : Fin cd.numOuter := ⟨cd.att r j 6, hb_lt⟩
          unfold attEntry at hs_lt; rw [if_neg h5] at hs_lt
          simp only [dif_pos hb_lt, List.length_ofFn] at hs_lt
          exact ⟨r, j, h5, b, rfl, ⟨s_n, hs_lt⟩, by unfold attPos; dsimp only [j] at hloc_a ⊢; omega⟩

/-- Injectivity of `origPos`, `auxPos`, `intPos`, `attPos` (when `att 5 = 0`). -/
private lemma origPos_inj {r₁ r₂ : Fin cd.m} {q₁ : Fin (cd.nO r₁)} {q₂ : Fin (cd.nO r₂)}
    (h : cd.origPos r₁ q₁ = cd.origPos r₂ q₂) : r₁ = r₂ ∧ HEq q₁ q₂ := by
  have h1 : ((List.ofFn (cd.origEntry r₁)).take q₁.1).flatten.length < (cd.cellPkts r₁).length := by
    have h0 : 0 < (cd.origEntry r₁ q₁).length := by unfold origEntry; simp
    obtain ⟨hl, _⟩ := flatten_getElem_of_pos (List.ofFn (cd.origEntry r₁)) q₁.1 (by simp) 0 (by simpa using h0)
    unfold cellPkts secOrig at *; simp only [List.length_append]; omega
  have h2 : ((List.ofFn (cd.origEntry r₂)).take q₂.1).flatten.length < (cd.cellPkts r₂).length := by
    have h0 : 0 < (cd.origEntry r₂ q₂).length := by unfold origEntry; simp
    obtain ⟨hl, _⟩ := flatten_getElem_of_pos (List.ofFn (cd.origEntry r₂)) q₂.1 (by simp) 0 (by simpa using h0)
    unfold cellPkts secOrig at *; simp only [List.length_append]; omega
  have hcell := flatten_pos_inj (List.ofFn cd.cellPkts) (i₁ := r₁.1) (i₂ := r₂.1) (by simp) (by simp) (by simpa using h1) (by simpa using h2) h
  have hr : r₁ = r₂ := Fin.ext hcell.1
  subst hr
  have h01 : 0 < (cd.origEntry r₁ q₁).length := by unfold origEntry; simp
  have h02 : 0 < (cd.origEntry r₁ q₂).length := by unfold origEntry; simp
  unfold origPos at h
  have hq := flatten_pos_inj (List.ofFn (cd.origEntry r₁)) (i₁ := q₁.1) (i₂ := q₂.1) (by simp) (by simp)
    (by simpa using h01) (by simpa using h02) (by omega)
  exact ⟨rfl, by rw [Fin.ext hq.1]⟩

private lemma auxPos_inj {r₁ r₂ : Fin cd.m} {a₁ : Fin (cd.nA r₁)} {a₂ : Fin (cd.nA r₂)}
    (h : cd.auxPos r₁ a₁ = cd.auxPos r₂ a₂) : r₁ = r₂ ∧ HEq a₁ a₂ := by
  have h1 : (cd.secOrig r₁).length + a₁.1 < (cd.cellPkts r₁).length := by
    unfold cellPkts secAux; simp only [List.length_append, List.length_ofFn]; omega
  have h2 : (cd.secOrig r₂).length + a₂.1 < (cd.cellPkts r₂).length := by
    unfold cellPkts secAux; simp only [List.length_append, List.length_ofFn]; omega
  have hcell := flatten_pos_inj (List.ofFn cd.cellPkts) (i₁ := r₁.1) (i₂ := r₂.1) (by simp) (by simp) (by simpa using h1) (by simpa using h2)
    (by unfold auxPos at h; dsimp only [cellOff] at h; omega)
  have hr : r₁ = r₂ := Fin.ext hcell.1
  subst hr
  unfold auxPos at h
  exact ⟨rfl, by rw [Fin.ext (show a₁.1 = a₂.1 by omega)]⟩

private lemma intPos_inj {r₁ r₂ : Fin cd.m} {b₁ : Fin (cd.nI r₁)} {b₂ : Fin (cd.nI r₂)}
    (h : cd.intPos r₁ b₁ = cd.intPos r₂ b₂) : r₁ = r₂ ∧ HEq b₁ b₂ := by
  have h1 : (cd.secOrig r₁).length + (cd.secAux r₁).length + b₁.1 < (cd.cellPkts r₁).length := by
    unfold cellPkts secInt; simp only [List.length_append, List.length_ofFn]; omega
  have h2 : (cd.secOrig r₂).length + (cd.secAux r₂).length + b₂.1 < (cd.cellPkts r₂).length := by
    unfold cellPkts secInt; simp only [List.length_append, List.length_ofFn]; omega
  have hcell := flatten_pos_inj (List.ofFn cd.cellPkts) (i₁ := r₁.1) (i₂ := r₂.1) (by simp) (by simp) (by simpa using h1) (by simpa using h2)
    (by unfold intPos at h; dsimp only [cellOff] at h; omega)
  have hr : r₁ = r₂ := Fin.ext hcell.1
  subst hr
  unfold intPos at h
  exact ⟨rfl, by rw [Fin.ext (show b₁.1 = b₂.1 by omega)]⟩

private lemma attPos4_inj {r₁ r₂ : Fin cd.m} {j₁ : Fin (cd.nT r₁)} {j₂ : Fin (cd.nT r₂)}
    (h5₁ : cd.att r₁ j₁ 5 = 0) (h5₂ : cd.att r₂ j₂ 5 = 0)
    (h : cd.attPos r₁ j₁ 0 = cd.attPos r₂ j₂ 0) : r₁ = r₂ ∧ HEq j₁ j₂ := by
  have h01 : 0 < (cd.attEntry r₁ j₁).length := by unfold attEntry; rw [if_pos h5₁]; simp
  have h02 : 0 < (cd.attEntry r₂ j₂).length := by unfold attEntry; rw [if_pos h5₂]; simp
  obtain ⟨hl1, _⟩ := flatten_getElem_of_pos (List.ofFn (cd.attEntry r₁)) j₁.1 (by simp) 0 (by simpa using h01)
  obtain ⟨hl2, _⟩ := flatten_getElem_of_pos (List.ofFn (cd.attEntry r₂)) j₂.1 (by simp) 0 (by simpa using h02)
  have h1 : (cd.secOrig r₁).length + (cd.secAux r₁).length + (cd.secInt r₁).length +
      ((List.ofFn (cd.attEntry r₁)).take j₁.1).flatten.length < (cd.cellPkts r₁).length := by
    unfold cellPkts secAtt at *; simp only [List.length_append]; omega
  have h2 : (cd.secOrig r₂).length + (cd.secAux r₂).length + (cd.secInt r₂).length +
      ((List.ofFn (cd.attEntry r₂)).take j₂.1).flatten.length < (cd.cellPkts r₂).length := by
    unfold cellPkts secAtt at *; simp only [List.length_append]; omega
  have hcell := flatten_pos_inj (List.ofFn cd.cellPkts) (i₁ := r₁.1) (i₂ := r₂.1) (by simp) (by simp)
    (by rw [List.getElem_ofFn]; exact h1) (by rw [List.getElem_ofFn]; exact h2)
    (by unfold attPos at h; dsimp only [cellOff] at h; omega)
  have hr : r₁ = r₂ := Fin.ext hcell.1
  subst hr
  unfold attPos at h
  have hj := flatten_pos_inj (List.ofFn (cd.attEntry r₁)) (i₁ := j₁.1) (i₂ := j₂.1) (by simp) (by simp)
    (by simpa using h01) (by simpa using h02) (by omega)
  exact ⟨rfl, by rw [Fin.ext hj.1]⟩

/-- Helper: `getD` at an in-bounds index equals `getElem`. -/
private lemma getD_eq_getElem {α : Type*} (L : List α) (i : ℕ) (h : i < L.length) (d : α) :
    L.getD i d = L[i]'h := by
  simp [List.getD, h]

/-- Tag decoding for any `k : Fin ctx.N_pkt` on `cd.x`. -/
private lemma tag_eq_1_iff (k : Fin ctx.N_pkt) :
    ctx.pktVal cd.x k 0 = 1 ↔ ∃ (r : Fin cd.m) (q : Fin (cd.nO r)), k.1 = cd.origPos r q := by
  have h6 := ctx.six_lt_two_pow_w
  constructor
  · intro ht1
    have hlt : k.1 < cd.allPkts.length := by
      by_contra hge
      rw [ctx.pktVal_packList] at ht1
      simp only [List.getD, List.getElem?_eq_none (by omega : cd.allPkts.length ≤ k.1), Option.getD_none] at ht1
      simp at ht1
    rcases cd.classify_pkt k.1 hlt with ⟨r, q, heq⟩ | ⟨r, q, hd, row, heq⟩ | ⟨r, a, heq⟩ | ⟨r, b, heq⟩ | ⟨r, j, h5, heq⟩ | ⟨r, j, h5, b, hb, s, heq⟩
    · exact ⟨r, q, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origDataPos_spec r q hd row
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q + 1 + row.1]'hlt' by congr 1, hg] at ht1
      simp only [mkPkt, Fin.val_zero] at ht1; rw [ctx.ofNat_toNat_of_lt 2 (by omega)] at ht1; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.auxPos_spec r a
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.auxPos r a]'hlt' by congr 1, hg] at ht1
      simp only [mkPkt, Fin.val_zero] at ht1; rw [ctx.ofNat_toNat_of_lt 3 (by omega)] at ht1; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.intPos_spec r b
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.intPos r b]'hlt' by congr 1, hg] at ht1
      simp only [mkPkt, Fin.val_zero] at ht1; rw [ctx.ofNat_toNat_of_lt 6 (by omega)] at ht1; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos4_spec r j h5
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j 0]'hlt' by congr 1, hg] at ht1
      simp only [mkPkt, Fin.val_zero] at ht1; rw [ctx.ofNat_toNat_of_lt 4 (by omega)] at ht1; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos5_spec r j h5 b hb s
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j s.1]'hlt' by congr 1, hg] at ht1
      simp only [mkPkt, Fin.val_zero] at ht1; rw [ctx.ofNat_toNat_of_lt 5 (by omega)] at ht1; omega
  · rintro ⟨r, q, heq⟩
    obtain ⟨hlt', hg⟩ := cd.origPos_spec r q
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.origPos r q]'hlt' by congr 1, hg]
    simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 1 (by omega)

private lemma tag_eq_3_iff (k : Fin ctx.N_pkt) :
    ctx.pktVal cd.x k 0 = 3 ↔ ∃ (r : Fin cd.m) (a : Fin (cd.nA r)), k.1 = cd.auxPos r a := by
  have h6 := ctx.six_lt_two_pow_w
  constructor
  · intro ht3
    have hlt : k.1 < cd.allPkts.length := by
      by_contra hge; rw [ctx.pktVal_packList] at ht3
      simp only [List.getD, List.getElem?_eq_none (by omega : cd.allPkts.length ≤ k.1), Option.getD_none] at ht3
      simp at ht3
    rcases cd.classify_pkt k.1 hlt with ⟨r, q, heq⟩ | ⟨r, q, hd, row, heq⟩ | ⟨r, a, heq⟩ | ⟨r, b, heq⟩ | ⟨r, j, h5, heq⟩ | ⟨r, j, h5, b, hb, s, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origPos_spec r q
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q]'hlt' by congr 1, hg] at ht3
      simp only [mkPkt, Fin.val_zero] at ht3; rw [ctx.ofNat_toNat_of_lt 1 (by omega)] at ht3; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origDataPos_spec r q hd row
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q + 1 + row.1]'hlt' by congr 1, hg] at ht3
      simp only [mkPkt, Fin.val_zero] at ht3; rw [ctx.ofNat_toNat_of_lt 2 (by omega)] at ht3; omega
    · exact ⟨r, a, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.intPos_spec r b
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.intPos r b]'hlt' by congr 1, hg] at ht3
      simp only [mkPkt, Fin.val_zero] at ht3; rw [ctx.ofNat_toNat_of_lt 6 (by omega)] at ht3; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos4_spec r j h5
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j 0]'hlt' by congr 1, hg] at ht3
      simp only [mkPkt, Fin.val_zero] at ht3; rw [ctx.ofNat_toNat_of_lt 4 (by omega)] at ht3; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos5_spec r j h5 b hb s
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j s.1]'hlt' by congr 1, hg] at ht3
      simp only [mkPkt, Fin.val_zero] at ht3; rw [ctx.ofNat_toNat_of_lt 5 (by omega)] at ht3; omega
  · rintro ⟨r, a, heq⟩
    obtain ⟨hlt', hg⟩ := cd.auxPos_spec r a
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.auxPos r a]'hlt' by congr 1, hg]
    simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 3 (by omega)

private lemma tag_eq_6_iff (k : Fin ctx.N_pkt) :
    ctx.pktVal cd.x k 0 = 6 ↔ ∃ (r : Fin cd.m) (b : Fin (cd.nI r)), k.1 = cd.intPos r b := by
  have h6 := ctx.six_lt_two_pow_w
  constructor
  · intro ht6
    have hlt : k.1 < cd.allPkts.length := by
      by_contra hge; rw [ctx.pktVal_packList] at ht6
      simp only [List.getD, List.getElem?_eq_none (by omega : cd.allPkts.length ≤ k.1), Option.getD_none] at ht6
      simp at ht6
    rcases cd.classify_pkt k.1 hlt with ⟨r, q, heq⟩ | ⟨r, q, hd, row, heq⟩ | ⟨r, a, heq⟩ | ⟨r, b, heq⟩ | ⟨r, j, h5, heq⟩ | ⟨r, j, h5, b, hb, s, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origPos_spec r q
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q]'hlt' by congr 1, hg] at ht6
      simp only [mkPkt, Fin.val_zero] at ht6; rw [ctx.ofNat_toNat_of_lt 1 (by omega)] at ht6; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origDataPos_spec r q hd row
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q + 1 + row.1]'hlt' by congr 1, hg] at ht6
      simp only [mkPkt, Fin.val_zero] at ht6; rw [ctx.ofNat_toNat_of_lt 2 (by omega)] at ht6; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.auxPos_spec r a
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.auxPos r a]'hlt' by congr 1, hg] at ht6
      simp only [mkPkt, Fin.val_zero] at ht6; rw [ctx.ofNat_toNat_of_lt 3 (by omega)] at ht6; omega
    · exact ⟨r, b, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos4_spec r j h5
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j 0]'hlt' by congr 1, hg] at ht6
      simp only [mkPkt, Fin.val_zero] at ht6; rw [ctx.ofNat_toNat_of_lt 4 (by omega)] at ht6; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos5_spec r j h5 b hb s
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j s.1]'hlt' by congr 1, hg] at ht6
      simp only [mkPkt, Fin.val_zero] at ht6; rw [ctx.ofNat_toNat_of_lt 5 (by omega)] at ht6; omega
  · rintro ⟨r, b, heq⟩
    obtain ⟨hlt', hg⟩ := cd.intPos_spec r b
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.intPos r b]'hlt' by congr 1, hg]
    simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 6 (by omega)

private lemma tag_eq_4_iff (k : Fin ctx.N_pkt) :
    ctx.pktVal cd.x k 0 = 4 ↔ ∃ (r : Fin cd.m) (j : Fin (cd.nT r)) (_h5 : cd.att r j 5 = 0), k.1 = cd.attPos r j 0 := by
  have h6 := ctx.six_lt_two_pow_w
  constructor
  · intro ht4
    have hlt : k.1 < cd.allPkts.length := by
      by_contra hge; rw [ctx.pktVal_packList] at ht4
      simp only [List.getD, List.getElem?_eq_none (by omega : cd.allPkts.length ≤ k.1), Option.getD_none] at ht4
      simp at ht4
    rcases cd.classify_pkt k.1 hlt with ⟨r, q, heq⟩ | ⟨r, q, hd, row, heq⟩ | ⟨r, a, heq⟩ | ⟨r, b, heq⟩ | ⟨r, j, h5, heq⟩ | ⟨r, j, h5, b, hb, s, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origPos_spec r q
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q]'hlt' by congr 1, hg] at ht4
      simp only [mkPkt, Fin.val_zero] at ht4; rw [ctx.ofNat_toNat_of_lt 1 (by omega)] at ht4; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origDataPos_spec r q hd row
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q + 1 + row.1]'hlt' by congr 1, hg] at ht4
      simp only [mkPkt, Fin.val_zero] at ht4; rw [ctx.ofNat_toNat_of_lt 2 (by omega)] at ht4; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.auxPos_spec r a
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.auxPos r a]'hlt' by congr 1, hg] at ht4
      simp only [mkPkt, Fin.val_zero] at ht4; rw [ctx.ofNat_toNat_of_lt 3 (by omega)] at ht4; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.intPos_spec r b
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.intPos r b]'hlt' by congr 1, hg] at ht4
      simp only [mkPkt, Fin.val_zero] at ht4; rw [ctx.ofNat_toNat_of_lt 6 (by omega)] at ht4; omega
    · exact ⟨r, j, h5, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos5_spec r j h5 b hb s
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j s.1]'hlt' by congr 1, hg] at ht4
      simp only [mkPkt, Fin.val_zero] at ht4; rw [ctx.ofNat_toNat_of_lt 5 (by omega)] at ht4; omega
  · rintro ⟨r, j, h5, heq⟩
    obtain ⟨hlt', hg⟩ := cd.attPos4_spec r j h5
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.attPos r j 0]'hlt' by congr 1, hg]
    simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 4 (by omega)

private lemma tag_eq_5_iff (k : Fin ctx.N_pkt) :
    ctx.pktVal cd.x k 0 = 5 ↔
      ∃ (r : Fin cd.m) (j : Fin (cd.nT r)) (_h5 : cd.att r j 5 ≠ 0) (b : Fin cd.numOuter)
        (_hb : cd.att r j 6 = b.1) (s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w)), k.1 = cd.attPos r j s.1 := by
  have h6 := ctx.six_lt_two_pow_w
  constructor
  · intro ht5
    have hlt : k.1 < cd.allPkts.length := by
      by_contra hge; rw [ctx.pktVal_packList] at ht5
      simp only [List.getD, List.getElem?_eq_none (by omega : cd.allPkts.length ≤ k.1), Option.getD_none] at ht5
      simp at ht5
    rcases cd.classify_pkt k.1 hlt with ⟨r, q, heq⟩ | ⟨r, q, hd, row, heq⟩ | ⟨r, a, heq⟩ | ⟨r, b, heq⟩ | ⟨r, j, h5, heq⟩ | ⟨r, j, h5, b, hb, s, heq⟩
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origPos_spec r q
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q]'hlt' by congr 1, hg] at ht5
      simp only [mkPkt, Fin.val_zero] at ht5; rw [ctx.ofNat_toNat_of_lt 1 (by omega)] at ht5; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.origDataPos_spec r q hd row
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.origPos r q + 1 + row.1]'hlt' by congr 1, hg] at ht5
      simp only [mkPkt, Fin.val_zero] at ht5; rw [ctx.ofNat_toNat_of_lt 2 (by omega)] at ht5; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.auxPos_spec r a
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.auxPos r a]'hlt' by congr 1, hg] at ht5
      simp only [mkPkt, Fin.val_zero] at ht5; rw [ctx.ofNat_toNat_of_lt 3 (by omega)] at ht5; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.intPos_spec r b
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.intPos r b]'hlt' by congr 1, hg] at ht5
      simp only [mkPkt, Fin.val_zero] at ht5; rw [ctx.ofNat_toNat_of_lt 6 (by omega)] at ht5; omega
    · exfalso; obtain ⟨hlt', hg⟩ := cd.attPos4_spec r j h5
      rw [ctx.pktVal_packList, getD_eq_getElem _ _ hlt, show cd.allPkts[k.1]'hlt = cd.allPkts[cd.attPos r j 0]'hlt' by congr 1, hg] at ht5
      simp only [mkPkt, Fin.val_zero] at ht5; rw [ctx.ofNat_toNat_of_lt 4 (by omega)] at ht5; omega
    · exact ⟨r, j, h5, b, hb, s, heq⟩
  · rintro ⟨r, j, h5, b, hb, s, heq⟩
    obtain ⟨hlt', hg⟩ := cd.attPos5_spec r j h5 b hb s
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.attPos r j s.1]'hlt' by congr 1, hg]
    simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 5 (by omega)

-- Exact decoded field values for each packet kind (assuming `cd.allPkts.length ≤ ctx.N_pkt`)

private lemma orig_fields (r : Fin cd.m) (q : Fin (cd.nO r)) (k : Fin ctx.N_pkt) (hk : k.1 = cd.origPos r q) :
    ctx.pktVal cd.x k 0 = 1 ∧
    ctx.pktVal cd.x k 1 = cd.cellId r ∧
    ctx.pktVal cd.x k 2 = q.1 ∧
    ctx.pktVal cd.x k 3 = (cd.origs r q).1.1 ∧
    ctx.pktVal cd.x k 4 = bitsToNat (cd.origs r q).2 ∧
    ctx.pktVal cd.x k 5 = (if decide ((cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R) then 1 else 0) := by
  obtain ⟨hlt, hg⟩ := cd.origPos_spec r q
  have h6 := ctx.six_lt_two_pow_w
  have hget : ∀ f : Fin 10, ctx.pktVal cd.x k f =
      (ctx.mkPkt 1 (cd.cellId r) q.1 (cd.origs r q).1.1 (bitsToNat (cd.origs r q).2)
        (if decide ((cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R) then 1 else 0) 0 0 0 f).toNat := by
    intro f
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.origPos r q]'hlt by congr 1, hg]
  have hμlt : bitsToNat (cd.origs r q).2 < 2 ^ ctx.w :=
    lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by norm_num) ctx.hμw)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget 0]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 1 (by omega)
  · rw [hget 1]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (cd.hcell_lt r)
  · rw [hget 2]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans q.2 (cd.hcells r).1)
  · rw [hget 3]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans (cd.origs r q).1.2 ctx.hHw)
  · rw [hget 4]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hμlt
  · rw [hget 5]; simp only [mkPkt]; split_ifs <;> exact ctx.ofNat_toNat_of_lt _ (by omega)

private lemma aux_fields (r : Fin cd.m) (a : Fin (cd.nA r)) (k : Fin ctx.N_pkt) (hk : k.1 = cd.auxPos r a) :
    ctx.pktVal cd.x k 0 = 3 ∧
    ctx.pktVal cd.x k 1 = cd.cellId r ∧
    ctx.pktVal cd.x k 2 = a.1 ∧
    ctx.pktVal cd.x k 3 = (cd.auxs r a).1 := by
  obtain ⟨hlt, hg⟩ := cd.auxPos_spec r a
  have h6 := ctx.six_lt_two_pow_w
  have hget : ∀ f : Fin 10, ctx.pktVal cd.x k f =
      (ctx.mkPkt 3 (cd.cellId r) a.1 (cd.auxs r a).1 0 0 0 0 0 f).toNat := by
    intro f
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.auxPos r a]'hlt by congr 1, hg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hget 0]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 3 (by omega)
  · rw [hget 1]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (cd.hcell_lt r)
  · rw [hget 2]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans a.2 (cd.hcells r).2.1)
  · rw [hget 3]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans (cd.auxs r a).2 ctx.hAuxNw)

private lemma int_fields (r : Fin cd.m) (b : Fin (cd.nI r)) (k : Fin ctx.N_pkt) (hk : k.1 = cd.intPos r b) :
    ctx.pktVal cd.x k 0 = 6 ∧
    ctx.pktVal cd.x k 1 = cd.cellId r ∧
    ctx.pktVal cd.x k 2 = b.1 ∧
    ctx.pktVal cd.x k 3 = cd.intW r b := by
  obtain ⟨hlt, hg⟩ := cd.intPos_spec r b
  have h6 := ctx.six_lt_two_pow_w
  have hget : ∀ f : Fin 10, ctx.pktVal cd.x k f =
      (ctx.mkPkt 6 (cd.cellId r) b.1 (cd.intW r b) 0 0 0 0 0 f).toNat := by
    intro f
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.intPos r b]'hlt by congr 1, hg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hget 0]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 6 (by omega)
  · rw [hget 1]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (cd.hcell_lt r)
  · rw [hget 2]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans b.2 (cd.hcells r).2.2.1)
  · rw [hget 3]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_of_le_of_lt ((cd.hcells r).2.2.2.2.1 b) ctx.hMWw)

private lemma att4_fields (r : Fin cd.m) (j : Fin (cd.nT r)) (h5 : cd.att r j 5 = 0)
    (k : Fin ctx.N_pkt) (hk : k.1 = cd.attPos r j 0) :
    ctx.pktVal cd.x k 0 = 4 ∧
    ctx.pktVal cd.x k 1 = cd.cellId r ∧
    ctx.pktVal cd.x k 2 = cd.att r j 0 ∧
    ctx.pktVal cd.x k 3 = cd.att r j 1 ∧
    (cd.att r j 0 = 0 → ctx.pktVal cd.x k 4 = cd.att r j 2 ∧ ctx.pktVal cd.x k 5 = cd.att r j 3) ∧
    ctx.pktVal cd.x k 6 = cd.att r j 4 ∧
    ctx.pktVal cd.x k 7 = cd.att r j 6 := by
  obtain ⟨hlt, hg⟩ := cd.attPos4_spec r j h5
  have h6 := ctx.six_lt_two_pow_w
  have hj := (cd.hcells r).2.2.2.2.2.2.1 j
  have hget : ∀ f : Fin 10, ctx.pktVal cd.x k f =
      (ctx.mkPkt 4 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
        (cd.att r j 3) (cd.att r j 4) (cd.att r j 6)
        (BitVec.ofNat ctx.w (if hb : cd.att r j 6 < cd.nI r then cd.intW r ⟨cd.att r j 6, hb⟩ else 0)) f).toNat := by
    intro f
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.attPos r j 0]'hlt by congr 1, hg]
  have hf0_lt : cd.att r j 0 < 2 ^ ctx.w := by have := hj.1; omega
  have hf1_lt : cd.att r j 1 < 2 ^ ctx.w := by
    have h01 : cd.att r j 0 = 0 ∨ cd.att r j 0 = 1 := by have := hj.1; omega
    rcases h01 with h0 | h1
    · exact lt_trans (hj.2.1 h0).1 (cd.hcells r).1
    · exact lt_trans (hj.2.2.1 h1) (cd.hcells r).2.1
  have hf4_lt : cd.att r j 4 < 2 ^ ctx.w := by have := hj.2.2.2.2.2.2; split_ifs at this <;> omega
  have hf6_lt : cd.att r j 6 < 2 ^ ctx.w := lt_trans (hj.2.2.2.2.1 h5) (cd.hcells r).2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget 0]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 4 (by omega)
  · rw [hget 1]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (cd.hcell_lt r)
  · rw [hget 2]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf0_lt
  · rw [hget 3]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf1_lt
  · intro h0
    refine ⟨?_, ?_⟩
    · rw [hget 4]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans (hj.2.1 h0).2.1 ctx.hEw)
    · rw [hget 5]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (by have := (hj.2.1 h0).2.2; omega)
  · rw [hget 6]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf4_lt
  · rw [hget 7]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf6_lt

private lemma att5_fields (r : Fin cd.m) (j : Fin (cd.nT r)) (h5 : cd.att r j 5 ≠ 0)
    (b : Fin cd.numOuter) (hb : cd.att r j 6 = b.1)
    (s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w))
    (k : Fin ctx.N_pkt) (hk : k.1 = cd.attPos r j s.1) :
    ctx.pktVal cd.x k 0 = 5 ∧
    ctx.pktVal cd.x k 1 = cd.cellId r ∧
    ctx.pktVal cd.x k 2 = cd.att r j 0 ∧
    ctx.pktVal cd.x k 3 = cd.att r j 1 ∧
    (cd.att r j 0 = 0 → ctx.pktVal cd.x k 4 = cd.att r j 2 ∧ ctx.pktVal cd.x k 5 = cd.att r j 3) ∧
    ctx.pktVal cd.x k 6 = cd.att r j 4 + s.1 * ctx.w ∧
    ctx.pktVal cd.x k 7 = min ctx.w (cd.outerW b - s.1 * ctx.w) ∧
    (∀ (off : Fin ctx.w) (hoff : off.1 < min ctx.w (cd.outerW b - s.1 * ctx.w)),
      ctx.pktBit cd.x k 8 off = cd.ζ b ⟨s.1 * ctx.w + off.1, by omega⟩) := by
  obtain ⟨hlt, hg⟩ := cd.attPos5_spec r j h5 b hb s
  have h6 := ctx.six_lt_two_pow_w
  have hw0 : 0 < ctx.w := by have := ctx.hw; omega
  have hj := (cd.hcells r).2.2.2.2.2.2.1 j
  have h5_1 : cd.att r j 5 = 1 := by have := hj.2.2.2.1; omega
  have hsw_lt : s.1 * ctx.w < cd.outerW b := by
    by_contra hge
    have hle : cd.outerW b + ctx.w - 1 < (s.1 + 1) * ctx.w := by rw [add_mul, one_mul]; omega
    have hdiv : (cd.outerW b + ctx.w - 1) / ctx.w < s.1 + 1 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hle)
    have := s.2; omega
  have hget : ∀ f : Fin 10, ctx.pktVal cd.x k f =
      (ctx.mkPkt 5 (cd.cellId r) (cd.att r j 0) (cd.att r j 1) (cd.att r j 2)
        (cd.att r j 3) (cd.att r j 4 + s.1 * ctx.w) (min ctx.w (cd.outerW b - s.1 * ctx.w))
        (BitVec.ofNat ctx.w
          (∑ off : Fin (min ctx.w (cd.outerW b - s.1 * ctx.w)),
            if hoff : s.1 * ctx.w + off.1 < cd.outerW b then
              if cd.ζ b ⟨s.1 * ctx.w + off.1, hoff⟩ then 2 ^ off.1 else 0
            else 0)) f).toNat := by
    intro f
    rw [ctx.pktVal_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.attPos r j s.1]'hlt by congr 1, hg]
  have hf0_lt : cd.att r j 0 < 2 ^ ctx.w := by have := hj.1; omega
  have hf1_lt : cd.att r j 1 < 2 ^ ctx.w := by
    have h01 : cd.att r j 0 = 0 ∨ cd.att r j 0 = 1 := by have := hj.1; omega
    rcases h01 with h0 | h1
    · exact lt_trans (hj.2.1 h0).1 (cd.hcells r).1
    · exact lt_trans (hj.2.2.1 h1) (cd.hcells r).2.1
  have hbd4 : cd.att r j 4 + cd.outerW b < 2 ^ ctx.w := by
    have h4 := hj.2.2.2.2.2.2
    have hcond : cd.att r j 5 = 1 ∧ cd.att r j 6 < cd.numOuter := ⟨h5_1, by rw [hb]; exact b.2⟩
    rw [dif_pos hcond] at h4
    have hbe : (⟨cd.att r j 6, hcond.2⟩ : Fin cd.numOuter) = b := Fin.ext hb
    rw [hbe] at h4; exact h4
  have hsub_lt : min ctx.w (cd.outerW b - s.1 * ctx.w) < 2 ^ ctx.w := by
    have hlt_pow : ctx.w < 2 ^ ctx.w := Nat.lt_two_pow_self
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget 0]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt 5 (by omega)
  · rw [hget 1]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (cd.hcell_lt r)
  · rw [hget 2]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf0_lt
  · rw [hget 3]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hf1_lt
  · intro h0
    refine ⟨?_, ?_⟩
    · rw [hget 4]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (lt_trans (hj.2.1 h0).2.1 ctx.hEw)
    · rw [hget 5]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (by have := (hj.2.1 h0).2.2; omega)
  · rw [hget 6]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ (by omega)
  · rw [hget 7]; simp only [mkPkt]; exact ctx.ofNat_toNat_of_lt _ hsub_lt
  · intro off hoff
    rw [ctx.pktBit_packList, getD_eq_getElem _ _ (by omega : k.1 < cd.allPkts.length)]
    rw [show cd.allPkts[k.1]'(by omega) = cd.allPkts[cd.attPos r j s.1]'hlt by congr 1, hg]
    change (BitVec.ofNat ctx.w _).getLsbD off.1 = _
    let subLen := min ctx.w (cd.outerW b - s.1 * ctx.w)
    let fz : Fin subLen → Bool := fun o =>
      if ho : s.1 * ctx.w + o.1 < cd.outerW b then cd.ζ b ⟨s.1 * ctx.w + o.1, ho⟩ else false
    have hsum_eq : (∑ o : Fin subLen,
        if ho : s.1 * ctx.w + o.1 < cd.outerW b then
          if cd.ζ b ⟨s.1 * ctx.w + o.1, ho⟩ then 2 ^ o.1 else 0
        else 0) = bitsToNat fz := by
      unfold bitsToNat; refine Finset.sum_congr rfl fun o _ => ?_
      dsimp only [fz]; split_ifs <;> simp_all
    rw [hsum_eq]
    have hlsb : (BitVec.ofNat ctx.w (bitsToNat fz)).getLsbD off.1 = fz ⟨off.1, hoff⟩ :=
      ctx.getLsbD_ofNat_bitsToNat fz (min_le_left _ _) ⟨off.1, hoff⟩
    rw [hlsb]
    dsimp only [fz]
    rw [dif_pos (by omega)]

private lemma validBit_eq_true : ctx.validBit cd.x = true := by
  unfold validBit
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- (1) Member uniqueness
    intro k₁ k₂ hne htag h13 ⟨hcid, hidx⟩
    rcases h13 with ht1 | ht3
    · obtain ⟨r₁, q₁, hk₁⟩ := (cd.tag_eq_1_iff k₁).mp ht1
      obtain ⟨r₂, q₂, hk₂⟩ := (cd.tag_eq_1_iff k₂).mp (htag.symm.trans ht1)
      have f₁ := cd.orig_fields r₁ q₁ k₁ hk₁
      have f₂ := cd.orig_fields r₂ q₂ k₂ hk₂
      rw [f₁.2.1, f₂.2.1] at hcid
      have hr : r₁ = r₂ := cd.hcell_inj hcid
      subst hr
      rw [f₁.2.2.1, f₂.2.2.1] at hidx
      have hq : q₁ = q₂ := Fin.ext hidx
      subst hq
      exact hne (Fin.ext (hk₁.trans hk₂.symm))
    · obtain ⟨r₁, a₁, hk₁⟩ := (cd.tag_eq_3_iff k₁).mp ht3
      obtain ⟨r₂, a₂, hk₂⟩ := (cd.tag_eq_3_iff k₂).mp (htag.symm.trans ht3)
      have f₁ := cd.aux_fields r₁ a₁ k₁ hk₁
      have f₂ := cd.aux_fields r₂ a₂ k₂ hk₂
      rw [f₁.2.1, f₂.2.1] at hcid
      have hr : r₁ = r₂ := cd.hcell_inj hcid
      subst hr
      rw [f₁.2.2.1, f₂.2.2.1] at hidx
      have ha : a₁ = a₂ := Fin.ext hidx
      subst ha
      exact hne (Fin.ext (hk₁.trans hk₂.symm))
  · -- (2) Bundle uniqueness
    intro k₁ k₂ hne ht1 ht2 ⟨hcid, hb⟩
    obtain ⟨r₁, b₁, hk₁⟩ := (cd.tag_eq_6_iff k₁).mp ht1
    obtain ⟨r₂, b₂, hk₂⟩ := (cd.tag_eq_6_iff k₂).mp ht2
    have f₁ := cd.int_fields r₁ b₁ k₁ hk₁
    have f₂ := cd.int_fields r₂ b₂ k₂ hk₂
    rw [f₁.2.1, f₂.2.1] at hcid
    have hr : r₁ = r₂ := cd.hcell_inj hcid
    subst hr
    rw [f₁.2.2.1, f₂.2.2.1] at hb
    have hbeq : b₁ = b₂ := Fin.ext hb
    subst hbeq
    exact hne (Fin.ext (hk₁.trans hk₂.symm))
  · -- (3) Tag-6 width ≤ M_W and fanout ≤ 2
    intro k₀ ht6
    obtain ⟨r, b, hk₀⟩ := (cd.tag_eq_6_iff k₀).mp ht6
    have f₀ := cd.int_fields r b k₀ hk₀
    refine ⟨by rw [f₀.2.2.2]; exact (cd.hcells r).2.2.2.2.1 b, ?_⟩
    let S := Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
      ctx.pktVal cd.x k_att 0 = 4 ∧ ctx.pktVal cd.x k_att 1 = ctx.pktVal cd.x k₀ 1 ∧
      ctx.pktVal cd.x k_att 7 = ctx.pktVal cd.x k₀ 2
    let T := Finset.univ.filter fun j : Fin (cd.nT r) => cd.att r j 5 = 0 ∧ cd.att r j 6 = b.1
    have hmap : ∀ k_att : { k // k ∈ S }, ∃ j : Fin (cd.nT r), j ∈ T ∧ k_att.1.1 = cd.attPos r j 0 := by
      intro ⟨ka, hka⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hka
      obtain ⟨r', j, h5, hpos⟩ := (cd.tag_eq_4_iff ka).mp hka.1
      have fa := cd.att4_fields r' j h5 ka hpos
      have hr' : r' = r := cd.hcell_inj (by rw [← fa.2.1, hka.2.1, f₀.2.1])
      subst hr'
      refine ⟨j, ?_, hpos⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h5, by rw [← fa.2.2.2.2.2.2, hka.2.2, f₀.2.2.1]⟩
    let f : { k // k ∈ S } → { j // j ∈ T } := fun ka => ⟨(hmap ka).choose, (hmap ka).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro ⟨k1, h1⟩ ⟨k2, h2⟩ heqf
      have hj_eq : (hmap ⟨k1, h1⟩).choose = (hmap ⟨k2, h2⟩).choose := congrArg Subtype.val heqf
      have hp1 := (hmap ⟨k1, h1⟩).choose_spec.2
      have hp2 := (hmap ⟨k2, h2⟩).choose_spec.2
      rw [hj_eq] at hp1
      exact Subtype.ext (Fin.ext (hp1.trans hp2.symm))
    have hle : S.card ≤ T.card := by
      rw [← Fintype.card_coe S, ← Fintype.card_coe T]
      exact Fintype.card_le_of_injective f hf_inj
    exact le_trans hle ((cd.hcells r).2.2.2.2.2.1 b)
  · -- (4) Member range validity
    intro k
    constructor
    · intro ht1
      obtain ⟨r, q, hk⟩ := (cd.tag_eq_1_iff k).mp ht1
      rw [(cd.orig_fields r q k hk).2.2.2.1]; exact (cd.origs r q).1.2
    · intro ht3
      obtain ⟨r, a, hk⟩ := (cd.tag_eq_3_iff k).mp ht3
      rw [(cd.aux_fields r a k hk).2.2.2]; exact (cd.auxs r a).2

private lemma bundleOwner_att4 (hlen : cd.allPkts.length ≤ ctx.N_pkt)
    (r : Fin cd.m) (j : Fin (cd.nT r)) (h5 : cd.att r j 5 = 0)
    (k_att : Fin ctx.N_pkt) (hk : k_att.1 = cd.attPos r j 0) :
    ctx.bundleOwner cd.x k_att =
      (true,
       ⟨cd.intPos r ⟨cd.att r j 6, ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5⟩,
        lt_of_lt_of_le (cd.intPos_spec r ⟨cd.att r j 6, ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5⟩).1 hlen⟩,
       cd.intW r ⟨cd.att r j 6, ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5⟩) := by
  let hb : cd.att r j 6 < cd.nI r := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5
  let b : Fin (cd.nI r) := ⟨cd.att r j 6, hb⟩
  let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
  have fa := cd.att4_fields r j h5 k_att hk
  have f₀ := cd.int_fields r b k₀ rfl
  have heq := ctx.bundleOwner_eq_of_unique cd.x k_att k₀
    ⟨f₀.1, by rw [f₀.2.1, fa.2.1], by rw [f₀.2.2.1, fa.2.2.2.2.2.2]⟩
    (fun k₁ ht6 hc1 hc2 => by
      obtain ⟨r₁, b₁, hk₁⟩ := (cd.tag_eq_6_iff k₁).mp ht6
      have f₁ := cd.int_fields r₁ b₁ k₁ hk₁
      have hr : r₁ = r := cd.hcell_inj (by rw [← f₁.2.1, hc1, fa.2.1])
      subst hr
      have hb' : b₁ = b := Fin.ext (by rw [← f₁.2.2.1, hc2, fa.2.2.2.2.2.2])
      subst hb'
      exact Fin.ext hk₁)
  rw [heq, f₀.2.2.2]

private lemma portRoute_orig (hlen : cd.allPkts.length ≤ ctx.N_pkt)
    (r : Fin cd.m) (q : Fin (cd.nO r)) (p' : Fin (ctx.localDeg (cd.origs r q).1)) :
    let k : Fin ctx.N_pkt := ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
    let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
    match cd.origWire r q p' with
    | Sum.inl ⟨b, off⟩ =>
        let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
        (ctx.portRoute cd.x k pExt).1 = true ∧
        (ctx.portRoute cd.x k pExt).2.1 = false ∧
        (ctx.portRoute cd.x k pExt).2.2.2.1 = (ctx.eBundle k₀ ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩).1
    | Sum.inr ⟨b, off⟩ =>
        (ctx.portRoute cd.x k pExt).1 = false ∧
        (ctx.portRoute cd.x k pExt).2.1 = true ∧
        (ctx.portRoute cd.x k pExt).2.2.2.1 = (ctx.ePin k pExt).1 ∧
        (ctx.portRoute cd.x k pExt).2.2.2.2 = cd.ζ b off := by
  intro k pExt
  have fo := cd.orig_fields r q k rfl
  let info := ctx.localPort (cd.origs r q).1 p'
  have hpd : ctx.portDesc cd.x k pExt = (info.1.1, info.2.1.1, if info.2.2 then 1 else 0) := by
    unfold portDesc
    have hv : ctx.pktVal cd.x k 3 < ctx.H := by rw [fo.2.2.2.1]; exact (cd.origs r q).1.2
    have hve : (⟨ctx.pktVal cd.x k 3, hv⟩ : Fin ctx.H) = (cd.origs r q).1 := Fin.ext fo.2.2.2.1
    have hp : pExt.1 < ctx.localDeg ⟨ctx.pktVal cd.x k 3, hv⟩ := by rw [hve]; exact p'.2
    rw [dif_pos fo.1, dif_pos hv, dif_pos hp]
    -- Transport localPort along hve
    have htr : ∀ (v₁ v₂ : Fin ctx.H) (he : v₁ = v₂) (hp1 : p'.1 < ctx.localDeg v₁) (hp2 : p'.1 < ctx.localDeg v₂),
        ctx.localPort v₁ ⟨p'.1, hp1⟩ = ctx.localPort v₂ ⟨p'.1, hp2⟩ := by
      intro v₁ v₂ he hp1 hp2; subst he; rfl
    rw [htr _ _ hve hp p'.2]
  have hnt3 : ctx.pktVal cd.x k 0 ≠ 3 := by rw [fo.1]; omega
  -- Helper: any matchInt k_att forces origWire = Sum.inl ⟨b, off⟩
  have hmatchI_implies : ∀ k_att : Fin ctx.N_pkt, ctx.matchInt cd.x k pExt k_att = true →
      ∃ (j : Fin (cd.nT r)) (h5 : cd.att r j 5 = 0) (hb : cd.att r j 6 < cd.nI r)
        (hlo : cd.att r j 4 ≤ info.2.1.1) (hhi : info.2.1.1 < cd.att r j 4 + cd.intW r ⟨cd.att r j 6, hb⟩),
        k_att.1 = cd.attPos r j 0 ∧
        cd.origWire r q p' = Sum.inl ⟨⟨cd.att r j 6, hb⟩, ⟨info.2.1.1 - cd.att r j 4, by omega⟩⟩ ∧
        (ctx.bundleOwner cd.x k_att).2.1 = ⟨cd.intPos r ⟨cd.att r j 6, hb⟩, lt_of_lt_of_le (cd.intPos_spec r _).1 hlen⟩ ∧
        (ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6 = info.2.1.1 - cd.att r j 4 := by
    intro k_att hmI
    simp only [matchInt, decide_eq_true_eq] at hmI
    obtain ⟨ht4, _, hc1, hdisj, hle, hlt⟩ := hmI
    obtain ⟨r', j, h5, hpos⟩ := (cd.tag_eq_4_iff k_att).mp ht4
    have fa := cd.att4_fields r' j h5 k_att hpos
    have hr' : r' = r := cd.hcell_inj (by rw [← fa.2.1, hc1, fo.2.1])
    subst r'
    rcases hdisj with ⟨_, hf0, hf1, hf2, hf3⟩ | ⟨ht3, _, _⟩
    · have ha0 : cd.att r j 0 = 0 := by rw [← fa.2.2.1, hf0]
      have ha1 : cd.att r j 1 = q.1 := by rw [← fa.2.2.2.1, hf1, fo.2.2.1]
      have ha23 := fa.2.2.2.2.1 ha0
      rw [hpd] at hf2 hf3 hle hlt; dsimp only at hf2 hf3 hle hlt
      have ha2 : cd.att r j 2 = info.1.1 := by rw [← ha23.1, hf2]
      have ha3 : cd.att r j 3 = (if info.2.2 then 1 else 0) := by rw [← ha23.2, hf3]
      have hb : cd.att r j 6 < cd.nI r := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5
      have hown := cd.bundleOwner_att4 hlen r j h5 k_att hpos
      rw [hown] at hlt; dsimp only at hlt
      rw [fa.2.2.2.2.2.1] at hle hlt
      have huniq := ((cd.hcells r).2.2.2.2.2.2.2.2.1 q p' j ha0 ha1 ha2 ha3 hle).1 h5 hb (by dsimp only [info] at *; omega)
      refine ⟨j, h5, hb, hle, by omega, hpos, huniq, by rw [hown], ?_⟩
      rw [hpd, fa.2.2.2.2.2.1]
    · exact absurd ht3 hnt3
  -- Helper: any matchOut k_att forces origWire = Sum.inr ⟨b, off⟩ and bit = ζ b off
  have hmatchO_implies : ∀ k_att : Fin ctx.N_pkt, ctx.matchOut cd.x k pExt k_att = true →
      ∃ (b : Fin cd.numOuter) (off : Fin (cd.outerW b)),
        cd.origWire r q p' = Sum.inr ⟨b, off⟩ ∧
        (if h : (ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6 < ctx.w
         then ctx.pktBit cd.x k_att 8 ⟨(ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6, h⟩ else false) =
          cd.ζ b off := by
    intro k_att hmO
    simp only [matchOut, decide_eq_true_eq] at hmO
    obtain ⟨ht5, hc1, hdisj, hle, hlt, hltw⟩ := hmO
    obtain ⟨r', j, h5, b, hb, s, hpos⟩ := (cd.tag_eq_5_iff k_att).mp ht5
    have fa := cd.att5_fields r' j h5 b hb s k_att hpos
    have hr' : r' = r := cd.hcell_inj (by rw [← fa.2.1, hc1, fo.2.1])
    subst r'
    rcases hdisj with ⟨_, hf0, hf1, hf2, hf3⟩ | ⟨ht3, _, _⟩
    · have ha0 : cd.att r j 0 = 0 := by rw [← fa.2.2.1, hf0]
      have ha1 : cd.att r j 1 = q.1 := by rw [← fa.2.2.2.1, hf1, fo.2.2.1]
      have ha23 := fa.2.2.2.2.1 ha0
      rw [hpd] at hf2 hf3 hle hlt hltw; dsimp only at hf2 hf3 hle hlt hltw
      have ha2 : cd.att r j 2 = info.1.1 := by rw [← ha23.1, hf2]
      have ha3 : cd.att r j 3 = (if info.2.2 then 1 else 0) := by rw [← ha23.2, hf3]
      rw [fa.2.2.2.2.2.1] at hle hlt hltw
      rw [fa.2.2.2.2.2.2.1] at hlt
      have h5_1 : cd.att r j 5 = 1 := by have := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.1; omega
      have hblt : cd.att r j 6 < cd.numOuter := by rw [hb]; exact b.2
      have hbe : (⟨cd.att r j 6, hblt⟩ : Fin cd.numOuter) = b := Fin.ext hb
      have hhi : info.2.1.1 < cd.att r j 4 + cd.outerW ⟨cd.att r j 6, hblt⟩ := by
        rw [hbe]; have := min_le_right ctx.w (cd.outerW b - s.1 * ctx.w); omega
      have huniq := ((cd.hcells r).2.2.2.2.2.2.2.2.1 q p' j ha0 ha1 ha2 ha3 (by dsimp only [info] at *; omega)).2 h5_1 hblt hhi
      have huniq' : cd.origWire r q p' = Sum.inr ⟨b, ⟨info.2.1.1 - cd.att r j 4, by rw [← hbe]; omega⟩⟩ := by
        rw [huniq]; congr 1; cases hbe; rfl
      refine ⟨b, ⟨info.2.1.1 - cd.att r j 4, by rw [← hbe]; omega⟩, huniq', ?_⟩
      rw [hpd, fa.2.2.2.2.2.1]; dsimp only
      rw [dif_pos hltw]
      have hzb := fa.2.2.2.2.2.2.2 ⟨info.2.1.1 - (cd.att r j 4 + s.1 * ctx.w), hltw⟩ hlt
      rw [hzb]; congr 1; apply Fin.ext; dsimp only; omega
    · exact absurd ht3 hnt3
  -- Split on origWire r q p'
  cases hwire : cd.origWire r q p' with
  | inl bo =>
    rcases bo with ⟨b, off⟩
    let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
    obtain ⟨j, hj0, hj1, hj2, hj3, hj4, hmatch⟩ := (cd.hcells r).2.2.2.2.2.2.2.1 q p'
    rw [hwire] at hmatch
    obtain ⟨hj5, hj6, hjoff⟩ := hmatch
    let ka : Fin ctx.N_pkt := ⟨cd.attPos r j 0, lt_of_lt_of_le (cd.attPos4_spec r j hj5).1 hlen⟩
    have fa := cd.att4_fields r j hj5 ka rfl
    have hown := cd.bundleOwner_att4 hlen r j hj5 ka rfl
    have hhex : ctx.matchInt cd.x k pExt ka = true := by
      unfold matchInt; rw [decide_eq_true_eq]
      have hbe : (⟨cd.att r j 6, ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 hj5⟩ : Fin (cd.nI r)) = b := Fin.ext hj6
      refine ⟨fa.1, by rw [hown], by rw [fa.2.1, fo.2.1],
        Or.inl ⟨fo.1, by rw [fa.2.2.1, hj0], by rw [fa.2.2.2.1, hj1, fo.2.2.1],
          by rw [(fa.2.2.2.2.1 hj0).1, hpd, hj2], by rw [(fa.2.2.2.2.1 hj0).2, hpd, hj3]⟩,
        by rw [fa.2.2.2.2.2.1, hpd]; exact hj4, ?_⟩
      rw [hown, hpd, fa.2.2.2.2.2.1]; dsimp only; rw [hbe, hjoff]; have := off.2; omega
    have hres := ctx.portRoute_eq_int cd.x k pExt k₀ off.1 ⟨ka, hhex⟩
      (fun k_att hmI => by
        obtain ⟨j', h5', hb', hlo', hhi', _, huniq, hown', hoff'⟩ := hmatchI_implies k_att hmI
        rw [hwire] at huniq
        have hpair := Sum.inl.inj huniq
        have hbeq : (⟨cd.att r j' 6, hb'⟩ : Fin (cd.nI r)) = b := (congrArg Sigma.fst hpair).symm
        have hoffeq : info.2.1.1 - cd.att r j' 4 = off.1 :=
          (congrArg (fun z : Σ b : Fin (cd.nI r), Fin (cd.intW r b) => z.2.1) hpair).symm
        refine ⟨by rw [hown', hbeq], by rw [hoff', hoffeq]⟩)
      (fun k_att => by
        cases h : ctx.matchOut cd.x k pExt k_att
        · rfl
        · exfalso; obtain ⟨b', off', huniq, _⟩ := hmatchO_implies k_att h
          rw [hwire] at huniq; exact nomatch huniq)
    exact hres
  | inr bo =>
    rcases bo with ⟨b, off⟩
    obtain ⟨j, hj0, hj1, hj2, hj3, hj4, hmatch⟩ := (cd.hcells r).2.2.2.2.2.2.2.1 q p'
    rw [hwire] at hmatch
    obtain ⟨hj5, hj6, hjoff⟩ := hmatch
    have hw0 : 0 < ctx.w := by have := ctx.hw; omega
    have h5ne : cd.att r j 5 ≠ 0 := by omega
    have hs_lt : off.1 / ctx.w < (cd.outerW b + ctx.w - 1) / ctx.w := by
      have h1 : off.1 / ctx.w * ctx.w ≤ off.1 := Nat.div_mul_le_self _ _
      have h2 : (off.1 / ctx.w + 1) * ctx.w ≤ cd.outerW b + ctx.w - 1 := by
        rw [add_mul, one_mul]; have := off.2; omega
      have h3 : off.1 / ctx.w + 1 ≤ (cd.outerW b + ctx.w - 1) / ctx.w :=
        Nat.le_div_iff_mul_le hw0 |>.mpr h2
      omega
    let s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w) := ⟨off.1 / ctx.w, hs_lt⟩
    let ka : Fin ctx.N_pkt := ⟨cd.attPos r j s.1, lt_of_lt_of_le (cd.attPos5_spec r j h5ne b hj6 s).1 hlen⟩
    have fa := cd.att5_fields r j h5ne b hj6 s ka rfl
    have hhex : ctx.matchOut cd.x k pExt ka = true := by
      unfold matchOut; rw [decide_eq_true_eq]
      have hdm := Nat.div_add_mod off.1 ctx.w
      have hmod_lt : off.1 % ctx.w < ctx.w := Nat.mod_lt _ hw0
      rw [mul_comm] at hdm
      have hs_val : s.1 = off.1 / ctx.w := rfl
      dsimp only [info] at *
      refine ⟨fa.1, by rw [fa.2.1, fo.2.1],
        Or.inl ⟨fo.1, by rw [fa.2.2.1, hj0], by rw [fa.2.2.2.1, hj1, fo.2.2.1],
          by rw [(fa.2.2.2.2.1 hj0).1, hpd, hj2], by rw [(fa.2.2.2.2.1 hj0).2, hpd, hj3]⟩,
        by rw [fa.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; omega,
        by rw [fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; have := off.2; exact lt_min_iff.mpr ⟨by omega, by omega⟩,
        by rw [fa.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; omega⟩
    exact ctx.portRoute_eq_out cd.x k pExt (cd.ζ b off) ⟨ka, hhex⟩
      (fun k_att hmO => by
        obtain ⟨b', off', huniq, hzb⟩ := hmatchO_implies k_att hmO
        rw [hwire] at huniq
        have hpair := Sum.inr.inj huniq
        have hbeq : b' = b := (congrArg Sigma.fst hpair).symm
        have hoffeq : HEq off' off := by cases hpair; rfl
        rw [hzb]; cases hbeq; cases hoffeq; rfl)
      (fun k_att => by
        cases h : ctx.matchInt cd.x k pExt k_att
        · rfl
        · exfalso; obtain ⟨_, _, _, _, _, _, huniq, _, _⟩ := hmatchI_implies k_att h
          rw [hwire] at huniq; exact nomatch huniq)

private lemma portRoute_aux (hlen : cd.allPkts.length ≤ ctx.N_pkt)
    (r : Fin cd.m) (a : Fin (cd.nA r)) (p' : Fin (ctx.auxArity (cd.auxs r a))) :
    let k : Fin ctx.N_pkt := ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
    let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
    match cd.auxWire r a p' with
    | Sum.inl ⟨b, off⟩ =>
        let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
        (ctx.portRoute cd.x k pExt).1 = true ∧
        (ctx.portRoute cd.x k pExt).2.1 = false ∧
        (ctx.portRoute cd.x k pExt).2.2.2.1 = (ctx.eBundle k₀ ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩).1
    | Sum.inr ⟨b, off⟩ =>
        (ctx.portRoute cd.x k pExt).1 = false ∧
        (ctx.portRoute cd.x k pExt).2.1 = true ∧
        (ctx.portRoute cd.x k pExt).2.2.2.1 = (ctx.ePin k pExt).1 ∧
        (ctx.portRoute cd.x k pExt).2.2.2.2 = cd.ζ b off := by
  intro k pExt
  have fa_k := cd.aux_fields r a k rfl
  have hnt1 : ctx.pktVal cd.x k 0 ≠ 1 := by rw [fa_k.1]; omega
  have hpd : ctx.portDesc cd.x k pExt = (0, p'.1, 0) := by
    unfold portDesc; rw [dif_neg hnt1, if_pos fa_k.1]
  have hmatchI_implies : ∀ k_att : Fin ctx.N_pkt, ctx.matchInt cd.x k pExt k_att = true →
      ∃ (j : Fin (cd.nT r)) (h5 : cd.att r j 5 = 0) (hb : cd.att r j 6 < cd.nI r)
        (hlo : cd.att r j 4 ≤ p'.1) (hhi : p'.1 < cd.att r j 4 + cd.intW r ⟨cd.att r j 6, hb⟩),
        cd.auxWire r a p' = Sum.inl ⟨⟨cd.att r j 6, hb⟩, ⟨p'.1 - cd.att r j 4, by omega⟩⟩ ∧
        (ctx.bundleOwner cd.x k_att).2.1 = ⟨cd.intPos r ⟨cd.att r j 6, hb⟩, lt_of_lt_of_le (cd.intPos_spec r _).1 hlen⟩ ∧
        (ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6 = p'.1 - cd.att r j 4 := by
    intro k_att hmI
    simp only [matchInt, decide_eq_true_eq] at hmI
    obtain ⟨ht4, _, hc1, hdisj, hle, hlt⟩ := hmI
    obtain ⟨r', j, h5, hpos⟩ := (cd.tag_eq_4_iff k_att).mp ht4
    have fa := cd.att4_fields r' j h5 k_att hpos
    have hr' : r' = r := cd.hcell_inj (by rw [← fa.2.1, hc1, fa_k.2.1])
    subst r'
    rcases hdisj with ⟨ht1, _, _, _, _⟩ | ⟨_, hf0, hf1⟩
    · exact absurd ht1 hnt1
    · have ha0 : cd.att r j 0 = 1 := by rw [← fa.2.2.1, hf0]
      have ha1 : cd.att r j 1 = a.1 := by rw [← fa.2.2.2.1, hf1, fa_k.2.2.1]
      rw [hpd] at hle hlt; dsimp only at hle hlt
      have hb : cd.att r j 6 < cd.nI r := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 h5
      have hown := cd.bundleOwner_att4 hlen r j h5 k_att hpos
      rw [hown] at hlt; dsimp only at hlt
      rw [fa.2.2.2.2.2.1] at hle hlt
      have huniq := ((cd.hcells r).2.2.2.2.2.2.2.2.2.2 a p' j ha0 ha1 hle).1 h5 hb (by omega)
      refine ⟨j, h5, hb, hle, by omega, huniq, by rw [hown], ?_⟩
      rw [hpd, fa.2.2.2.2.2.1]
  have hmatchO_implies : ∀ k_att : Fin ctx.N_pkt, ctx.matchOut cd.x k pExt k_att = true →
      ∃ (b : Fin cd.numOuter) (off : Fin (cd.outerW b)),
        cd.auxWire r a p' = Sum.inr ⟨b, off⟩ ∧
        (if h : (ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6 < ctx.w
         then ctx.pktBit cd.x k_att 8 ⟨(ctx.portDesc cd.x k pExt).2.1 - ctx.pktVal cd.x k_att 6, h⟩ else false) =
          cd.ζ b off := by
    intro k_att hmO
    simp only [matchOut, decide_eq_true_eq] at hmO
    obtain ⟨ht5, hc1, hdisj, hle, hlt, hltw⟩ := hmO
    obtain ⟨r', j, h5, b, hb, s, hpos⟩ := (cd.tag_eq_5_iff k_att).mp ht5
    have fa := cd.att5_fields r' j h5 b hb s k_att hpos
    have hr' : r' = r := cd.hcell_inj (by rw [← fa.2.1, hc1, fa_k.2.1])
    subst r'
    rcases hdisj with ⟨ht1, _, _, _, _⟩ | ⟨_, hf0, hf1⟩
    · exact absurd ht1 hnt1
    · have ha0 : cd.att r j 0 = 1 := by rw [← fa.2.2.1, hf0]
      have ha1 : cd.att r j 1 = a.1 := by rw [← fa.2.2.2.1, hf1, fa_k.2.2.1]
      rw [hpd] at hle hlt hltw; dsimp only at hle hlt hltw
      rw [fa.2.2.2.2.2.1] at hle hlt hltw
      rw [fa.2.2.2.2.2.2.1] at hlt
      have h5_1 : cd.att r j 5 = 1 := by have := ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.1; omega
      have hblt : cd.att r j 6 < cd.numOuter := by rw [hb]; exact b.2
      have hbe : (⟨cd.att r j 6, hblt⟩ : Fin cd.numOuter) = b := Fin.ext hb
      have hhi : p'.1 < cd.att r j 4 + cd.outerW ⟨cd.att r j 6, hblt⟩ := by
        rw [hbe]; have := min_le_right ctx.w (cd.outerW b - s.1 * ctx.w); omega
      have huniq := ((cd.hcells r).2.2.2.2.2.2.2.2.2.2 a p' j ha0 ha1 (by omega)).2 h5_1 hblt hhi
      have huniq' : cd.auxWire r a p' = Sum.inr ⟨b, ⟨p'.1 - cd.att r j 4, by rw [← hbe]; omega⟩⟩ := by
        rw [huniq]; congr 1; cases hbe; rfl
      refine ⟨b, ⟨p'.1 - cd.att r j 4, by rw [← hbe]; omega⟩, huniq', ?_⟩
      rw [hpd, fa.2.2.2.2.2.1]; dsimp only
      rw [dif_pos hltw]
      have hzb := fa.2.2.2.2.2.2.2 ⟨p'.1 - (cd.att r j 4 + s.1 * ctx.w), hltw⟩ hlt
      rw [hzb]; congr 1; apply Fin.ext; dsimp only; omega
  cases hwire : cd.auxWire r a p' with
  | inl bo =>
    rcases bo with ⟨b, off⟩
    let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
    obtain ⟨j, hj0, hj1, hj4, hmatch⟩ := (cd.hcells r).2.2.2.2.2.2.2.2.2.1 a p'
    rw [hwire] at hmatch
    obtain ⟨hj5, hj6, hjoff⟩ := hmatch
    let ka : Fin ctx.N_pkt := ⟨cd.attPos r j 0, lt_of_lt_of_le (cd.attPos4_spec r j hj5).1 hlen⟩
    have fa := cd.att4_fields r j hj5 ka rfl
    have hown := cd.bundleOwner_att4 hlen r j hj5 ka rfl
    have hhex : ctx.matchInt cd.x k pExt ka = true := by
      unfold matchInt; rw [decide_eq_true_eq]
      have hbe : (⟨cd.att r j 6, ((cd.hcells r).2.2.2.2.2.2.1 j).2.2.2.2.1 hj5⟩ : Fin (cd.nI r)) = b := Fin.ext hj6
      refine ⟨fa.1, by rw [hown], by rw [fa.2.1, fa_k.2.1],
        Or.inr ⟨fa_k.1, by rw [fa.2.2.1, hj0], by rw [fa.2.2.2.1, hj1, fa_k.2.2.1]⟩,
        by rw [fa.2.2.2.2.2.1, hpd]; exact hj4, ?_⟩
      rw [hown, hpd, fa.2.2.2.2.2.1]; dsimp only; rw [hbe, hjoff]; have := off.2; omega
    exact ctx.portRoute_eq_int cd.x k pExt k₀ off.1 ⟨ka, hhex⟩
      (fun k_att hmI => by
        obtain ⟨j', h5', hb', hlo', hhi', huniq, hown', hoff'⟩ := hmatchI_implies k_att hmI
        rw [hwire] at huniq
        have hpair := Sum.inl.inj huniq
        have hbeq : (⟨cd.att r j' 6, hb'⟩ : Fin (cd.nI r)) = b := (congrArg Sigma.fst hpair).symm
        have hoffeq : p'.1 - cd.att r j' 4 = off.1 :=
          (congrArg (fun z : Σ b : Fin (cd.nI r), Fin (cd.intW r b) => z.2.1) hpair).symm
        refine ⟨by rw [hown', hbeq], by rw [hoff', hoffeq]⟩)
      (fun k_att => by
        cases h : ctx.matchOut cd.x k pExt k_att
        · rfl
        · exfalso; obtain ⟨b', off', huniq, _⟩ := hmatchO_implies k_att h
          rw [hwire] at huniq; exact nomatch huniq)
  | inr bo =>
    rcases bo with ⟨b, off⟩
    obtain ⟨j, hj0, hj1, hj4, hmatch⟩ := (cd.hcells r).2.2.2.2.2.2.2.2.2.1 a p'
    rw [hwire] at hmatch
    obtain ⟨hj5, hj6, hjoff⟩ := hmatch
    have hw0 : 0 < ctx.w := by have := ctx.hw; omega
    have h5ne : cd.att r j 5 ≠ 0 := by omega
    have hs_lt : off.1 / ctx.w < (cd.outerW b + ctx.w - 1) / ctx.w := by
      have h1 : off.1 / ctx.w * ctx.w ≤ off.1 := Nat.div_mul_le_self _ _
      have h2 : (off.1 / ctx.w + 1) * ctx.w ≤ cd.outerW b + ctx.w - 1 := by
        rw [add_mul, one_mul]; have := off.2; omega
      have h3 : off.1 / ctx.w + 1 ≤ (cd.outerW b + ctx.w - 1) / ctx.w :=
        Nat.le_div_iff_mul_le hw0 |>.mpr h2
      omega
    let s : Fin ((cd.outerW b + ctx.w - 1) / ctx.w) := ⟨off.1 / ctx.w, hs_lt⟩
    let ka : Fin ctx.N_pkt := ⟨cd.attPos r j s.1, lt_of_lt_of_le (cd.attPos5_spec r j h5ne b hj6 s).1 hlen⟩
    have fa := cd.att5_fields r j h5ne b hj6 s ka rfl
    have hhex : ctx.matchOut cd.x k pExt ka = true := by
      unfold matchOut; rw [decide_eq_true_eq]
      have hdm := Nat.div_add_mod off.1 ctx.w
      have hmod_lt : off.1 % ctx.w < ctx.w := Nat.mod_lt _ hw0
      rw [mul_comm] at hdm
      have hs_val : s.1 = off.1 / ctx.w := rfl
      refine ⟨fa.1, by rw [fa.2.1, fa_k.2.1],
        Or.inr ⟨fa_k.1, by rw [fa.2.2.1, hj0], by rw [fa.2.2.2.1, hj1, fa_k.2.2.1]⟩,
        by rw [fa.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; omega,
        by rw [fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; have := off.2; exact lt_min_iff.mpr ⟨by omega, by omega⟩,
        by rw [fa.2.2.2.2.2.1, hpd, hs_val, hjoff]; dsimp only; omega⟩
    exact ctx.portRoute_eq_out cd.x k pExt (cd.ζ b off) ⟨ka, hhex⟩
      (fun k_att hmO => by
        obtain ⟨b', off', huniq, hzb⟩ := hmatchO_implies k_att hmO
        rw [hwire] at huniq
        have hpair := Sum.inr.inj huniq
        have hbeq : b' = b := (congrArg Sigma.fst hpair).symm
        have hoffeq : HEq off' off := by cases hpair; rfl
        rw [hzb]; cases hbeq; cases hoffeq; rfl)
      (fun k_att => by
        cases h : ctx.matchInt cd.x k pExt k_att
        · rfl
        · exfalso; obtain ⟨_, _, _, _, _, huniq, _, _⟩ := hmatchI_implies k_att h
          rw [hwire] at huniq; exact nomatch huniq)

private lemma rootVertTable_orig (hlen : cd.allPkts.length ≤ ctx.N_pkt)
    (r : Fin cd.m) (q : Fin (cd.nO r)) (hv0 : (cd.origs r q).1.1 = 0)
    (i : Fin ctx.nV_r) (a : Fin (ctx.deg_r i) → Bool) :
    let k : Fin ctx.N_pkt := ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
    let nP := Nat.clog 2 (ctx.numPos0 + 1)
    let ℓ_tab := nP + ctx.ν + ctx.w + 3
    let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + ctx.g_tab) → Bool := fun inp =>
      Fin.foldl ctx.g_tab
        (fun wv g =>
          Function.update wv ⟨ℓ_tab + 1 + g.1, by omega⟩
            (ctx.gateFn g (wv ⟨ctx.in1 g, by have := ctx.hin1 g; omega⟩)
                          (wv ⟨ctx.in2 g, by have := ctx.hin2 g; omega⟩)))
        (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
    let D_bkt : Fin ctx.S → BitVec ctx.w := fun row =>
      if bitsToNat (cd.origs r q).2 * ctx.S + row.1 < ctx.R
      then cd.D (bitsToNat (cd.origs r q).2 * ctx.S + row.1) else 0
    let inp : Fin ℓ_tab → Bool := fun j =>
      if _h1 : j.1 < nP then Nat.testBit (ctx.posOf i).1 j.1
      else if h2 : j.1 < nP + ctx.s_exp then Nat.testBit (ctx.rowOf i).1 (j.1 - nP)
      else if h3 : j.1 < nP + ctx.ν then (cd.origs r q).2 ⟨j.1 - (nP + ctx.s_exp), by unfold μ; omega⟩
      else if _h4 : j.1 < nP + ctx.ν + ctx.w then (D_bkt (ctx.rowOf i)).getLsbD (j.1 - (nP + ctx.ν))
      else
        let q' := j.1 - (nP + ctx.ν + ctx.w)
        if hq : q' < ctx.deg_r i then a ⟨q', hq⟩ else false
    ctx.rootVertTable cd.x k i a = if circEval inp ctx.tabOut then (1 : ZMod p) else 0 := by
  intro k nP ℓ_tab circEval D_bkt inp
  unfold rootVertTable
  have hinp_eq : (fun j : Fin ℓ_tab =>
      if _h1 : j.1 < nP then Nat.testBit (ctx.posOf i).1 j.1
      else if h2 : j.1 < nP + ctx.s_exp then Nat.testBit (ctx.rowOf i).1 (j.1 - nP)
      else if h3 : j.1 < nP + ctx.ν then
        ctx.pktBit cd.x k 4 ⟨j.1 - (nP + ctx.s_exp), by have := ctx.hμw; omega⟩
      else if h4 : j.1 < nP + ctx.ν + ctx.w then
        if hkD : decide (ctx.pktVal cd.x k 5 = 1) = true ∧ k.1 + 1 + (ctx.rowOf i).1 < ctx.N_pkt then
          ctx.pktBit cd.x ⟨k.1 + 1 + (ctx.rowOf i).1, hkD.2⟩ 8 ⟨j.1 - (nP + ctx.ν), by omega⟩
        else false
      else
        let q' := j.1 - (nP + ctx.ν + ctx.w)
        if hq : q' < ctx.deg_r i then a ⟨q', hq⟩ else false) = inp := by
    funext j; dsimp only [inp]
    split_ifs with h1 h2 h3 h4 hkD
    · rfl
    · rfl
    · obtain ⟨hlt, hg⟩ := cd.origPos_spec r q
      dsimp only [k]
      rw [ctx.pktBit_packList, getD_eq_getElem _ _ hlt, hg]; simp only [mkPkt]
      exact ctx.getLsbD_ofNat_bitsToNat (cd.origs r q).2 ctx.hμw ⟨j.1 - (nP + ctx.s_exp), by unfold μ; omega⟩
    · have fo := cd.orig_fields r q k rfl
      have hd : (cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R := by
        have h5 := hkD.1; rw [decide_eq_true_eq, fo.2.2.2.2.2] at h5
        by_contra hnd; rw [decide_eq_false hnd] at h5; simp at h5
      obtain ⟨hltD, hgD⟩ := cd.origDataPos_spec r q hd (ctx.rowOf i)
      dsimp only [k]
      rw [ctx.pktBit_packList, getD_eq_getElem _ _ hltD, hgD]; rfl
    · have fo := cd.orig_fields r q k rfl
      by_cases hd : (cd.origs r q).1.1 = 0 ∧ bitsToNat (cd.origs r q).2 * ctx.S < ctx.R
      · exfalso; apply hkD
        refine ⟨by rw [decide_eq_true_eq, fo.2.2.2.2.2, decide_eq_true hd]; rfl,
                lt_of_lt_of_le (cd.origDataPos_spec r q hd (ctx.rowOf i)).1 hlen⟩
      · have hge : ¬ (bitsToNat (cd.origs r q).2 * ctx.S + (ctx.rowOf i).1 < ctx.R) := by
          have : ¬ (bitsToNat (cd.origs r q).2 * ctx.S < ctx.R) := fun h => hd ⟨hv0, h⟩
          omega
        dsimp only [D_bkt]; rw [if_neg hge]; simp
    · rfl
    · rfl
  exact congrArg (fun b => if b then (1 : ZMod p) else 0) (congrFun (congrArg circEval hinp_eq) ctx.tabOut)

private def isFree (e : Fin ctx.E_tot) : Prop :=
  if he1 : e.1 < ctx.N_pkt * ctx.M_E then
    have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
    ctx.privActive cd.x ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩
      ⟨e.1 % ctx.M_E, Nat.mod_lt _ hME⟩ = true
  else if _he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) then
    False
  else
    have hidx : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
      have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
      have := e.2; omega
    ctx.bundleActive cd.x
      ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx)⟩
      ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩ = true

private def forcedVal (e : Fin ctx.E_tot) : Bool :=
  if _he1 : e.1 < ctx.N_pkt * ctx.M_E then false
  else if he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) then
    if (ctx.portRoute cd.x
          ⟨(e.1 - ctx.N_pkt * ctx.M_E) / ctx.M_ext,
            Nat.div_lt_of_lt_mul (by
              have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.M_ext * ctx.N_pkt := by ring
              omega)⟩
          ⟨(e.1 - ctx.N_pkt * ctx.M_E) % ctx.M_ext,
            Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at he2; omega)⟩).2.1
    then
      (ctx.portRoute cd.x
          ⟨(e.1 - ctx.N_pkt * ctx.M_E) / ctx.M_ext,
            Nat.div_lt_of_lt_mul (by
              have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.M_ext * ctx.N_pkt := by ring
              omega)⟩
          ⟨(e.1 - ctx.N_pkt * ctx.M_E) % ctx.M_ext,
            Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at he2; omega)⟩).2.2.2.2
    else false
  else false

private abbrev IntT := (r : Fin cd.m) → (b : Fin (cd.nI r)) → Fin (cd.intW r b) → Bool
private abbrev PrivOT := (r : Fin cd.m) → (q : Fin (cd.nO r)) → (cd.origs r q).1.1 = 0 → Fin ctx.nE_r → Bool
private abbrev PrivAT := (r : Fin cd.m) → (a : Fin (cd.nA r)) → Fin (ctx.auxNet (cd.auxs r a)).numIntEdges → Bool
private abbrev Dom := cd.IntT × cd.PrivOT × cd.PrivAT

private noncomputable def embed (d : cd.Dom) (e : Fin ctx.E_tot) : Bool :=
  if he1 : e.1 < ctx.N_pkt * ctx.M_E then
    have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
    let k : Fin ctx.N_pkt := ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩
    let el : ℕ := e.1 % ctx.M_E
    if h1 : ∃ (r : Fin cd.m) (q : Fin (cd.nO r)), k.1 = cd.origPos r q then
      let r := h1.choose; let q := h1.choose_spec.choose
      if hv0 : (cd.origs r q).1.1 = 0 then
        if hel : el < ctx.nE_r then d.2.1 r q hv0 ⟨el, hel⟩ else false
      else false
    else if h3 : ∃ (r : Fin cd.m) (a : Fin (cd.nA r)), k.1 = cd.auxPos r a then
      let r := h3.choose; let a := h3.choose_spec.choose
      if hel : el < (ctx.auxNet (cd.auxs r a)).numIntEdges then d.2.2 r a ⟨el, hel⟩ else false
    else false
  else if _he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) then
    cd.forcedVal e
  else
    have hidx : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
      have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
      have := e.2; omega
    let k₀ : Fin ctx.N_pkt := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx)⟩
    let off : ℕ := (e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W
    if h6 : ∃ (r : Fin cd.m) (b : Fin (cd.nI r)), k₀.1 = cd.intPos r b then
      let r := h6.choose; let b := h6.choose_spec.choose
      if hoff : off < cd.intW r b then d.1 r b ⟨off, hoff⟩ else false
    else false

private lemma embed_orig (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom)
    (r : Fin cd.m) (q : Fin (cd.nO r)) (hv0 : (cd.origs r q).1.1 = 0) (el : Fin ctx.nE_r) :
    cd.embed d (ctx.ePriv ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le el.2 (le_max_left _ _)⟩) = d.2.1 r q hv0 el := by
  let k : Fin ctx.N_pkt := ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
  have helM : el.1 < ctx.M_E := lt_of_lt_of_le el.2 (le_max_left _ _)
  have hlt := ctx.ePriv_lt_bound k ⟨el.1, helM⟩
  have hME : 0 < ctx.M_E := lt_of_le_of_lt (Nat.zero_le _) helM
  have hdiv : (ctx.ePriv k ⟨el.1, helM⟩).1 / ctx.M_E = k.1 := by
    dsimp [ePriv]; rw [mul_comm, Nat.mul_add_div hME, Nat.div_eq_of_lt helM, add_zero]
  have hmod : (ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E = el.1 := by
    dsimp [ePriv]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt helM]
  have hex : ∃ (r' : Fin cd.m) (q' : Fin (cd.nO r')),
      (⟨(ctx.ePriv k ⟨el.1, helM⟩).1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ : Fin ctx.N_pkt).1 = cd.origPos r' q' :=
    ⟨r, q, by dsimp; exact hdiv⟩
  unfold embed
  rw [dif_pos hlt, dif_pos hex]
  have hspec : cd.origPos r q = cd.origPos hex.choose hex.choose_spec.choose :=
    hdiv.symm.trans hex.choose_spec.choose_spec
  obtain ⟨hr, hq⟩ := cd.origPos_inj hspec
  have htr : ∀ (r₁ r₂ : Fin cd.m) (hr : r₁ = r₂) (q₁ : Fin (cd.nO r₁)) (q₂ : Fin (cd.nO r₂)) (hq : HEq q₁ q₂)
      (hv01 : (cd.origs r₁ q₁).1.1 = 0),
      (if hv : (cd.origs r₂ q₂).1.1 = 0 then
         if hel : (ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E < ctx.nE_r then d.2.1 r₂ q₂ hv ⟨(ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E, hel⟩ else false
       else false) = d.2.1 r₁ q₁ hv01 el := by
    intro r₁ r₂ hr q₁ q₂ hq hv01; subst hr; cases eq_of_heq hq
    rw [dif_pos hv01, dif_pos (by rw [hmod]; exact el.2)]
    exact congrArg (d.2.1 r₁ q₁ hv01) (Fin.ext hmod)
  exact htr r hex.choose hr q hex.choose_spec.choose hq hv0

private lemma embed_aux (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom)
    (r : Fin cd.m) (a : Fin (cd.nA r)) (el : Fin (ctx.auxNet (cd.auxs r a)).numIntEdges) :
    cd.embed d (ctx.ePriv ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le (lt_of_lt_of_le el.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩) = d.2.2 r a el := by
  let k : Fin ctx.N_pkt := ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
  have helM : el.1 < ctx.M_E := lt_of_lt_of_le (lt_of_lt_of_le el.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)
  have hlt := ctx.ePriv_lt_bound k ⟨el.1, helM⟩
  have hME : 0 < ctx.M_E := lt_of_le_of_lt (Nat.zero_le _) helM
  have hdiv : (ctx.ePriv k ⟨el.1, helM⟩).1 / ctx.M_E = k.1 := by
    dsimp [ePriv]; rw [mul_comm, Nat.mul_add_div hME, Nat.div_eq_of_lt helM, add_zero]
  have hmod : (ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E = el.1 := by
    dsimp [ePriv]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt helM]
  have hno1 : ¬ ∃ (r' : Fin cd.m) (q' : Fin (cd.nO r')),
      (⟨(ctx.ePriv k ⟨el.1, helM⟩).1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ : Fin ctx.N_pkt).1 = cd.origPos r' q' := by
    rintro ⟨r', q', hpos⟩
    have hp : k.1 = cd.origPos r' q' := hdiv.symm.trans hpos
    have ht1 := (cd.tag_eq_1_iff k).mpr ⟨r', q', hp⟩
    have ht3 := (cd.tag_eq_3_iff k).mpr ⟨r, a, rfl⟩
    omega
  have hex : ∃ (r' : Fin cd.m) (a' : Fin (cd.nA r')),
      (⟨(ctx.ePriv k ⟨el.1, helM⟩).1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ : Fin ctx.N_pkt).1 = cd.auxPos r' a' :=
    ⟨r, a, by dsimp; exact hdiv⟩
  unfold embed
  rw [dif_pos hlt, dif_neg hno1, dif_pos hex]
  have hspec : cd.auxPos r a = cd.auxPos hex.choose hex.choose_spec.choose :=
    hdiv.symm.trans hex.choose_spec.choose_spec
  obtain ⟨hr, ha⟩ := cd.auxPos_inj hspec
  have htr : ∀ (r₁ r₂ : Fin cd.m) (hr : r₁ = r₂) (a₁ : Fin (cd.nA r₁)) (a₂ : Fin (cd.nA r₂)) (ha : HEq a₁ a₂)
      (el1 : Fin (ctx.auxNet (cd.auxs r₁ a₁)).numIntEdges) (hmod1 : (ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E = el1.1),
      (if hel : (ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E < (ctx.auxNet (cd.auxs r₂ a₂)).numIntEdges
       then d.2.2 r₂ a₂ ⟨(ctx.ePriv k ⟨el.1, helM⟩).1 % ctx.M_E, hel⟩ else false) = d.2.2 r₁ a₁ el1 := by
    intro r₁ r₂ hr a₁ a₂ ha el1 hmod1; subst hr; cases eq_of_heq ha
    rw [dif_pos (by rw [hmod1]; exact el1.2)]; exact congrArg (d.2.2 r₁ a₁) (Fin.ext hmod1)
  exact htr r hex.choose hr a hex.choose_spec.choose ha el hmod

private lemma embed_int (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom)
    (r : Fin cd.m) (b : Fin (cd.nI r)) (off : Fin (cd.intW r b)) :
    cd.embed d (ctx.eBundle ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
      ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩) = d.1 r b off := by
  let k₀ : Fin ctx.N_pkt := ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
  have hoffM : off.1 < ctx.M_W := lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)
  have hge := ctx.eBundle_ge_bound k₀ ⟨off.1, hoffM⟩
  have hge1 : ¬ (ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 < ctx.N_pkt * ctx.M_E := by
    have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hge2 : ¬ (ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) := by omega
  have hsub : (ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) = k₀.1 * ctx.M_W + off.1 := by
    dsimp [eBundle]; omega
  have hdiv : ((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W = k₀.1 := by
    rw [hsub, mul_comm, Nat.mul_add_div ctx.hMW1, Nat.div_eq_of_lt hoffM, add_zero]
  have hmod : ((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W = off.1 := by
    rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoffM]
  have hex : ∃ (r' : Fin cd.m) (b' : Fin (cd.nI r')),
      (⟨((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W,
        Nat.div_lt_of_lt_mul (by
          have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.M_W * ctx.N_pkt := by unfold E_tot; ring
          have := (ctx.eBundle k₀ ⟨off.1, hoffM⟩).2; omega)⟩ : Fin ctx.N_pkt).1 = cd.intPos r' b' :=
    ⟨r, b, by dsimp; exact hdiv⟩
  unfold embed
  rw [dif_neg hge1, dif_neg hge2, dif_pos hex]
  have hspec : cd.intPos r b = cd.intPos hex.choose hex.choose_spec.choose :=
    hdiv.symm.trans hex.choose_spec.choose_spec
  obtain ⟨hr, hb⟩ := cd.intPos_inj hspec
  have htr : ∀ (r₁ r₂ : Fin cd.m) (hr : r₁ = r₂) (b₁ : Fin (cd.nI r₁)) (b₂ : Fin (cd.nI r₂)) (hb : HEq b₁ b₂)
      (off1 : Fin (cd.intW r₁ b₁)) (hmod1 : ((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W = off1.1),
      (if hoff : ((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W < cd.intW r₂ b₂
       then d.1 r₂ b₂ ⟨((ctx.eBundle k₀ ⟨off.1, hoffM⟩).1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, hoff⟩ else false) = d.1 r₁ b₁ off1 := by
    intro r₁ r₂ hr b₁ b₂ hb off1 hmod1; subst hr; cases eq_of_heq hb
    rw [dif_pos (by rw [hmod1]; exact off1.2)]; exact congrArg (d.1 r₁ b₁) (Fin.ext hmod1)
  exact htr r hex.choose hr b hex.choose_spec.choose hb off hmod

private lemma embed_pin (d : cd.Dom) (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    cd.embed d (ctx.ePin k p') = if (ctx.portRoute cd.x k p').2.1 then (ctx.portRoute cd.x k p').2.2.2.2 else false := by
  have hbd := ctx.ePin_bounds k p'
  have hge1 : ¬ (ctx.ePin k p').1 < ctx.N_pkt * ctx.M_E := by omega
  unfold embed forcedVal
  rw [dif_neg hge1, dif_pos hbd.2, dif_neg hge1, dif_pos hbd.2]
  have hMext : 0 < ctx.M_ext := lt_of_le_of_lt (Nat.zero_le _) p'.2
  have hsub : (ctx.ePin k p').1 - ctx.N_pkt * ctx.M_E = k.1 * ctx.M_ext + p'.1 := by dsimp [ePin]; omega
  have hk_eq : (⟨((ctx.ePin k p').1 - ctx.N_pkt * ctx.M_E) / ctx.M_ext,
      Nat.div_lt_of_lt_mul (by
        have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.M_ext * ctx.N_pkt := by ring
        omega)⟩ : Fin ctx.N_pkt) = k :=
    Fin.ext (by dsimp; rw [hsub, mul_comm, Nat.mul_add_div hMext, Nat.div_eq_of_lt p'.2, add_zero])
  have hp_eq : (⟨((ctx.ePin k p').1 - ctx.N_pkt * ctx.M_E) % ctx.M_ext, Nat.mod_lt _ hMext⟩ : Fin ctx.M_ext) = p' :=
    Fin.ext (by dsimp; rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p'.2])
  rw [hk_eq, hp_eq]

private lemma embed_nonfree (d : cd.Dom) (e : Fin ctx.E_tot) (hnf : ¬ cd.isFree e) :
    cd.embed d e = cd.forcedVal e := by
  have hval := cd.validBit_eq_true
  unfold isFree at hnf
  unfold embed forcedVal
  by_cases he1 : e.1 < ctx.N_pkt * ctx.M_E
  · rw [dif_pos he1] at hnf
    rw [dif_pos he1, dif_pos he1]
    have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
    let k : Fin ctx.N_pkt := ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩
    change ¬ ctx.privActive cd.x k ⟨e.1 % ctx.M_E, Nat.mod_lt _ hME⟩ = true at hnf
    by_cases h1 : ∃ (r : Fin cd.m) (q : Fin (cd.nO r)), k.1 = cd.origPos r q
    · rw [dif_pos h1]
      let r := h1.choose; let q := h1.choose_spec.choose
      have hk := h1.choose_spec.choose_spec
      have fo := cd.orig_fields r q k hk
      by_cases hv0 : (cd.origs r q).1.1 = 0
      · rw [dif_pos hv0]
        by_cases hel : e.1 % ctx.M_E < ctx.nE_r
        · exfalso; apply hnf; unfold privActive
          rw [hval, Bool.true_and, if_pos fo.1, decide_eq_true_eq]
          exact ⟨by rw [fo.2.2.2.1]; exact hv0, hel⟩
        · rw [dif_neg hel]
      · rw [dif_neg hv0]
    · rw [dif_neg h1]
      by_cases h3 : ∃ (r : Fin cd.m) (a : Fin (cd.nA r)), k.1 = cd.auxPos r a
      · rw [dif_pos h3]
        let r := h3.choose; let a := h3.choose_spec.choose
        have hk := h3.choose_spec.choose_spec
        have fa := cd.aux_fields r a k hk
        by_cases hel : e.1 % ctx.M_E < (ctx.auxNet (cd.auxs r a)).numIntEdges
        · exfalso; apply hnf; unfold privActive
          have hnt1 : ctx.pktVal cd.x k 0 ≠ 1 := by rw [fa.1]; omega
          have ha : ctx.pktVal cd.x k 3 < ctx.numAuxTypes := by rw [fa.2.2.2]; exact (cd.auxs r a).2
          have hae : (⟨ctx.pktVal cd.x k 3, ha⟩ : Fin ctx.numAuxTypes) = cd.auxs r a := Fin.ext fa.2.2.2
          rw [hval, Bool.true_and, if_neg hnt1, if_pos fa.1, dif_pos ha, hae, decide_eq_true_eq]
          exact hel
        · rw [dif_neg hel]
      · rw [dif_neg h3]
  · rw [dif_neg he1] at hnf
    rw [dif_neg he1, dif_neg he1]
    by_cases he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext)
    · rw [dif_pos he2, dif_pos he2]
    · rw [dif_neg he2] at hnf
      rw [dif_neg he2, dif_neg he2]
      have hidx : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
        have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
        have := e.2; omega
      let k₀ : Fin ctx.N_pkt := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx)⟩
      change ¬ ctx.bundleActive cd.x k₀ ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩ = true at hnf
      by_cases h6 : ∃ (r : Fin cd.m) (b : Fin (cd.nI r)), k₀.1 = cd.intPos r b
      · rw [dif_pos h6]
        let r := h6.choose; let b := h6.choose_spec.choose
        have hk₀ := h6.choose_spec.choose_spec
        have f₀ := cd.int_fields r b k₀ hk₀
        by_cases hoff : (e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W < cd.intW r b
        · exfalso; apply hnf; unfold bundleActive
          rw [hval, Bool.true_and, decide_eq_true_eq]
          exact ⟨f₀.1, by rw [f₀.2.2.2]; exact hoff⟩
        · rw [dif_neg hoff]
      · rw [dif_neg h6]

private lemma embed_inj (hlen : cd.allPkts.length ≤ ctx.N_pkt) : Function.Injective cd.embed := by
  intro ⟨i1, po1, pa1⟩ ⟨i2, po2, pa2⟩ heq
  have hi : i1 = i2 := by
    funext r b off
    have h := congrFun heq (ctx.eBundle ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
      ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩)
    rw [cd.embed_int hlen, cd.embed_int hlen] at h; exact h
  have hpo : po1 = po2 := by
    funext r q hv0 el
    have h := congrFun heq (ctx.ePriv ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le el.2 (le_max_left _ _)⟩)
    rw [cd.embed_orig hlen, cd.embed_orig hlen] at h; exact h
  have hpa : pa1 = pa2 := by
    funext r a el
    have h := congrFun heq (ctx.ePriv ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le (lt_of_lt_of_le el.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩)
    rw [cd.embed_aux hlen, cd.embed_aux hlen] at h; exact h
  subst hi; subst hpo; subst hpa; rfl

private lemma embed_surj (hlen : cd.allPkts.length ≤ ctx.N_pkt) (σ : Fin ctx.E_tot → Bool)
    (hσ : ∀ e : Fin ctx.E_tot, ¬ cd.isFree e → σ e = cd.forcedVal e) :
    ∃ d : cd.Dom, cd.embed d = σ := by
  have hval := cd.validBit_eq_true
  let intA : cd.IntT := fun r b off =>
    σ (ctx.eBundle ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
      ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩)
  let privO : cd.PrivOT := fun r q _ el =>
    σ (ctx.ePriv ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le el.2 (le_max_left _ _)⟩)
  let privA : cd.PrivAT := fun r a el =>
    σ (ctx.ePriv ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
      ⟨el.1, lt_of_lt_of_le (lt_of_lt_of_le el.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩)
  refine ⟨⟨intA, privO, privA⟩, ?_⟩
  funext e
  by_cases hfr : cd.isFree e
  · unfold isFree at hfr
    by_cases he1 : e.1 < ctx.N_pkt * ctx.M_E
    · rw [dif_pos he1] at hfr
      have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
      let k : Fin ctx.N_pkt := ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩
      let el : Fin ctx.M_E := ⟨e.1 % ctx.M_E, Nat.mod_lt _ hME⟩
      have he_eq : e = ctx.ePriv k el := Fin.ext (by dsimp [ePriv, k, el]; rw [mul_comm]; exact (Nat.div_add_mod e.1 ctx.M_E).symm)
      change ctx.privActive cd.x k el = true at hfr
      unfold privActive at hfr; rw [hval, Bool.true_and] at hfr
      by_cases ht1 : ctx.pktVal cd.x k 0 = 1
      · rw [if_pos ht1, decide_eq_true_eq] at hfr
        obtain ⟨r, q, hk⟩ := (cd.tag_eq_1_iff k).mp ht1
        have fo := cd.orig_fields r q k hk
        have hv0 : (cd.origs r q).1.1 = 0 := by rw [← fo.2.2.2.1]; exact hfr.1
        have hk_eq : k = ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩ := Fin.ext hk
        rw [he_eq, hk_eq]
        exact cd.embed_orig hlen ⟨intA, privO, privA⟩ r q hv0 ⟨el.1, hfr.2⟩
      · rw [if_neg ht1] at hfr
        by_cases ht3 : ctx.pktVal cd.x k 0 = 3
        · rw [if_pos ht3] at hfr
          obtain ⟨r, a, hk⟩ := (cd.tag_eq_3_iff k).mp ht3
          have fa := cd.aux_fields r a k hk
          have ha : ctx.pktVal cd.x k 3 < ctx.numAuxTypes := by rw [fa.2.2.2]; exact (cd.auxs r a).2
          rw [dif_pos ha, decide_eq_true_eq] at hfr
          have hae : (⟨ctx.pktVal cd.x k 3, ha⟩ : Fin ctx.numAuxTypes) = cd.auxs r a := Fin.ext fa.2.2.2
          rw [hae] at hfr
          have hk_eq : k = ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩ := Fin.ext hk
          rw [he_eq, hk_eq]
          exact cd.embed_aux hlen ⟨intA, privO, privA⟩ r a ⟨el.1, hfr⟩
        · rw [if_neg ht3] at hfr; exact absurd hfr Bool.false_ne_true
    · rw [dif_neg he1] at hfr
      by_cases he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext)
      · rw [dif_pos he2] at hfr; exact False.elim hfr
      · rw [dif_neg he2] at hfr
        have hidx : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
          have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
          have := e.2; omega
        let k₀ : Fin ctx.N_pkt := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx)⟩
        let off : Fin ctx.M_W := ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩
        have he_eq : e = ctx.eBundle k₀ off := Fin.ext (by
          dsimp [eBundle, k₀, off]; have hdm := Nat.div_add_mod (e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) ctx.M_W; rw [mul_comm] at hdm; omega)
        change ctx.bundleActive cd.x k₀ off = true at hfr
        unfold bundleActive at hfr; rw [hval, Bool.true_and, decide_eq_true_eq] at hfr
        obtain ⟨r, b, hk₀⟩ := (cd.tag_eq_6_iff k₀).mp hfr.1
        have f₀ := cd.int_fields r b k₀ hk₀
        have hoff : off.1 < cd.intW r b := by rw [← f₀.2.2.2]; exact hfr.2
        have hk_eq : k₀ = ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩ := Fin.ext hk₀
        rw [he_eq, hk_eq]
        exact cd.embed_int hlen ⟨intA, privO, privA⟩ r b ⟨off.1, hoff⟩
  · rw [cd.embed_nonfree ⟨intA, privO, privA⟩ e hfr, hσ e hfr]

private lemma zero_of_bad_edge (σ : Fin ctx.E_tot → Bool)
    (hbad : ∃ e : Fin ctx.E_tot, ¬ cd.isFree e ∧ σ e ≠ cd.forcedVal e) :
    (∏ v : Fin ctx.V_tot, ctx.vertTable cd.x v (fun q => Sum.elim σ Fin.elim0 (ctx.vertWire cd.x v q))) = 0 := by
  have hval := cd.validBit_eq_true
  obtain ⟨e, hnf, hne⟩ := hbad
  unfold isFree at hnf
  by_cases he1 : e.1 < ctx.N_pkt * ctx.M_E
  · rw [dif_pos he1] at hnf
    have hME : 0 < ctx.M_E := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1; omega
    let v : Fin ctx.V_tot := ⟨ctx.N_pkt * (ctx.M_V + ctx.M_ext) + e.1, by
      have : ctx.V_tot = ctx.N_pkt * (ctx.M_V + ctx.M_ext) + ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_W := by unfold V_tot; ring
      omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hnv1 : ¬ v.1 < ctx.N_pkt * ctx.M_V := by dsimp [v]; have : ctx.N_pkt * ctx.M_V ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega); omega
    have hnv2 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) := by dsimp [v]; omega
    have hv3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := by
      dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) = ctx.N_pkt * (ctx.M_V + ctx.M_ext) + ctx.N_pkt * ctx.M_E := by ring
      omega
    have hsub : v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext) = e.1 := by dsimp [v]; omega
    have hk_eq : ctx.vKillPrivK v hv3 hnv2 = ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he1)⟩ := Fin.ext (by dsimp [vKillPrivK]; rw [hsub])
    have he_eq : ctx.vKillPrivE v hv3 hnv2 = ⟨e.1 % ctx.M_E, Nat.mod_lt _ hME⟩ := Fin.ext (by dsimp [vKillPrivE]; rw [hsub])
    have he_back : ctx.ePriv (ctx.vKillPrivK v hv3 hnv2) (ctx.vKillPrivE v hv3 hnv2) = e := by
      apply Fin.ext; dsimp [ePriv, vKillPrivK, vKillPrivE]; rw [hsub, mul_comm]; exact Nat.div_add_mod e.1 ctx.M_E
    have hfv : cd.forcedVal e = false := by unfold forcedVal; rw [dif_pos he1]
    have hσt : σ e = true := by cases h : σ e <;> simp_all
    unfold vertTable; rw [dif_neg hnv1, dif_neg hnv2, dif_pos hv3, dif_neg (by rw [hk_eq, he_eq]; exact hnf)]
    simp only [vertWire, hnv1, hnv2, hv3, dite_false, dite_true, Sum.elim_inl, he_back, hσt]; simp
  · rw [dif_neg he1] at hnf
    by_cases he2 : e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext)
    · have hMext : 0 < ctx.M_ext := Nat.pos_of_ne_zero fun h0 => by rw [h0, add_zero] at he2; omega
      let idx := e.1 - ctx.N_pkt * ctx.M_E
      have hidx : idx < ctx.N_pkt * ctx.M_ext := by
        have : ctx.N_pkt * (ctx.M_E + ctx.M_ext) = ctx.N_pkt * ctx.M_E + ctx.N_pkt * ctx.M_ext := by ring
        omega
      let v : Fin ctx.V_tot := ⟨ctx.N_pkt * ctx.M_V + idx, by
        have : ctx.V_tot = ctx.N_pkt * ctx.M_V + ctx.N_pkt * ctx.M_ext + ctx.N_pkt * (ctx.M_E + ctx.M_W) := by unfold V_tot; ring
        omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      have hnv1 : ¬ v.1 < ctx.N_pkt * ctx.M_V := by dsimp [v]; omega
      have hv2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) := by
        dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext) = ctx.N_pkt * ctx.M_V + ctx.N_pkt * ctx.M_ext := by ring
        omega
      have hsub : v.1 - ctx.N_pkt * ctx.M_V = idx := by dsimp [v]; omega
      have hk_v : ctx.vPinK v hv2 hnv1 = ⟨idx / ctx.M_ext, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_ext ctx.N_pkt]; exact hidx)⟩ :=
        Fin.ext (by dsimp [vPinK]; rw [hsub])
      have hp_v : ctx.vPinP v hv2 hnv1 = ⟨idx % ctx.M_ext, Nat.mod_lt _ hMext⟩ :=
        Fin.ext (by dsimp [vPinP]; rw [hsub])
      have he_back : ctx.ePin (ctx.vPinK v hv2 hnv1) (ctx.vPinP v hv2 hnv1) = e := by
        apply Fin.ext; dsimp [ePin, vPinK, vPinP]; rw [hsub]; have hdm := Nat.div_add_mod idx ctx.M_ext; rw [mul_comm] at hdm; omega
      have hfv : cd.forcedVal e =
          (if (ctx.portRoute cd.x (ctx.vPinK v hv2 hnv1) (ctx.vPinP v hv2 hnv1)).2.1
           then (ctx.portRoute cd.x (ctx.vPinK v hv2 hnv1) (ctx.vPinP v hv2 hnv1)).2.2.2.2 else false) := by
        unfold forcedVal; rw [dif_neg he1, dif_pos he2, hk_v, hp_v]
      unfold vertTable; rw [dif_neg hnv1, dif_pos hv2]
      simp only [vertWire, hnv1, hv2, dite_false, dite_true, Sum.elim_inl, he_back, hval, Bool.true_and]
      rw [← hfv]
      cases h1 : σ e <;> cases h2 : cd.forcedVal e <;> simp_all
    · rw [dif_neg he2] at hnf
      let idx := e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)
      have hidx : idx < ctx.N_pkt * ctx.M_W := by
        have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
        have := e.2; omega
      let v : Fin ctx.V_tot := ⟨ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + idx, by
        have : ctx.V_tot = ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) + ctx.N_pkt * ctx.M_W := by unfold V_tot; ring
        omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      have hnv1 : ¬ v.1 < ctx.N_pkt * ctx.M_V := by
        dsimp [v]; have : ctx.N_pkt * ctx.M_V ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := Nat.mul_le_mul_left _ (by omega); omega
      have hnv2 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) := by
        dsimp [v]; have : ctx.N_pkt * (ctx.M_V + ctx.M_ext) ≤ ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := Nat.mul_le_mul_left _ (by omega); omega
      have hnv3 : ¬ v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) := by dsimp [v]; omega
      have hsub : v.1 - ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) = idx := by dsimp [v]; omega
      have hk_eq : ctx.vKillBundK v hnv3 = ⟨idx / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx)⟩ :=
        Fin.ext (by dsimp [vKillBundK]; rw [hsub])
      have ho_eq : ctx.vKillBundOff v hnv3 = ⟨idx % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩ :=
        Fin.ext (by dsimp [vKillBundOff]; rw [hsub])
      have he_back : ctx.eBundle (ctx.vKillBundK v hnv3) (ctx.vKillBundOff v hnv3) = e := by
        apply Fin.ext; dsimp [eBundle, vKillBundK, vKillBundOff]; rw [hsub]; have hdm := Nat.div_add_mod idx ctx.M_W; rw [mul_comm] at hdm; omega
      have hfv : cd.forcedVal e = false := by unfold forcedVal; rw [dif_neg he1, dif_neg he2]
      have hσt : σ e = true := by cases h : σ e <;> simp_all
      unfold vertTable; rw [dif_neg hnv1, dif_neg hnv2, dif_neg hnv3, dif_neg (by rw [hk_eq, ho_eq]; exact hnf)]
      simp only [vertWire, hnv1, hnv2, hnv3, dite_false, Sum.elim_inl, he_back, hσt]; simp

private lemma eval_eq_sum_dom (hlen : cd.allPkts.length ≤ ctx.N_pkt) :
    (ctx.cellEvalNet cd.x).eval Fin.elim0 =
      ∑ d : cd.Dom, ∏ v : Fin ctx.V_tot,
        ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q)) := by
  unfold TensorNet.eval
  let P : (Fin ctx.E_tot → Bool) → Prop := fun σ => ∀ e : Fin ctx.E_tot, ¬ cd.isFree e → σ e = cd.forcedVal e
  have hfilt : (∑ σ : Fin ctx.E_tot → Bool,
      ∏ v : Fin ctx.V_tot, ctx.vertTable cd.x v (fun q => Sum.elim σ Fin.elim0 (ctx.vertWire cd.x v q))) =
      ∑ σ ∈ Finset.univ.filter P,
        ∏ v : Fin ctx.V_tot, ctx.vertTable cd.x v (fun q => Sum.elim σ Fin.elim0 (ctx.vertWire cd.x v q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hP : P σ
    · rw [if_pos hP]
    · rw [if_neg hP]
      have hex : ∃ e : Fin ctx.E_tot, ¬ cd.isFree e ∧ σ e ≠ cd.forcedVal e := by
        by_contra hall; apply hP; intro e hnf; by_contra hne; exact hall ⟨e, hnf, hne⟩
      exact cd.zero_of_bad_edge σ hex
  change (∑ σ : Fin ctx.E_tot → Bool,
    ∏ v : Fin ctx.V_tot, ctx.vertTable cd.x v (fun q => Sum.elim σ Fin.elim0 (ctx.vertWire cd.x v q))) = _
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun d _ => cd.embed d) ?_ ?_ ?_ ?_
  · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cd.embed_nonfree d⟩
  · intro d₁ _ d₂ _ h; exact cd.embed_inj hlen h
  · intro σ hσ
    obtain ⟨d, hd⟩ := cd.embed_surj hlen σ (Finset.mem_filter.mp hσ).2
    exact ⟨d, Finset.mem_univ _, hd⟩
  · intro _ _; rfl

private def extOrig (intA : cd.IntT) (r : Fin cd.m) (q : Fin (cd.nO r))
    (p' : Fin (ctx.localDeg (cd.origs r q).1)) : Bool :=
  match cd.origWire r q p' with
  | Sum.inl ⟨b, off⟩ => intA r b off
  | Sum.inr ⟨b, off⟩ => cd.ζ b off

private def extAux (intA : cd.IntT) (r : Fin cd.m) (a : Fin (cd.nA r))
    (p' : Fin (ctx.auxArity (cd.auxs r a))) : Bool :=
  match cd.auxWire r a p' with
  | Sum.inl ⟨b, off⟩ => intA r b off
  | Sum.inr ⟨b, off⟩ => cd.ζ b off

private def origProdAt (intA : cd.IntT) (r : Fin cd.m) (q : Fin (cd.nO r))
    (σ : (cd.origs r q).1.1 = 0 → Fin ctx.nE_r → Bool) : ZMod p :=
  if hv0 : (cd.origs r q).1.1 = 0 then
    let nP := Nat.clog 2 (ctx.numPos0 + 1)
    let ℓ_tab := nP + ctx.ν + ctx.w + 3
    let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + ctx.g_tab) → Bool := fun inp =>
      Fin.foldl ctx.g_tab
        (fun wv g =>
          Function.update wv ⟨ℓ_tab + 1 + g.1, by omega⟩
            (ctx.gateFn g (wv ⟨ctx.in1 g, by have := ctx.hin1 g; omega⟩)
                          (wv ⟨ctx.in2 g, by have := ctx.hin2 g; omega⟩)))
        (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
    let D_bkt : Fin ctx.S → BitVec ctx.w := fun row =>
      if bitsToNat (cd.origs r q).2 * ctx.S + row.1 < ctx.R
      then cd.D (bitsToNat (cd.origs r q).2 * ctx.S + row.1) else 0
    let rootTab : ∀ i : Fin ctx.nV_r, (Fin (ctx.deg_r i) → Bool) → ZMod p := fun i a =>
      let inp : Fin ℓ_tab → Bool := fun j =>
        if _h1 : j.1 < nP then Nat.testBit (ctx.posOf i).1 j.1
        else if h2 : j.1 < nP + ctx.s_exp then Nat.testBit (ctx.rowOf i).1 (j.1 - nP)
        else if h3 : j.1 < nP + ctx.ν then (cd.origs r q).2 ⟨j.1 - (nP + ctx.s_exp), by unfold μ; omega⟩
        else if _h4 : j.1 < nP + ctx.ν + ctx.w then (D_bkt (ctx.rowOf i)).getLsbD (j.1 - (nP + ctx.ν))
        else
          let q' := j.1 - (nP + ctx.ν + ctx.w)
          if hq : q' < ctx.deg_r i then a ⟨q', hq⟩ else false
      if circEval inp ctx.tabOut then (1 : ZMod p) else 0
    have hv0_eq : (cd.origs r q).1 = ctx.v0 := Fin.ext hv0
    ∏ i : Fin ctx.nV_r,
      rootTab i (fun q' =>
        Sum.elim (σ hv0) (fun p' => cd.extOrig intA r q ⟨p'.1, by rw [hv0_eq]; exact p'.2⟩) (ctx.wire_r i q'))
  else
    let net := ctx.nonRootNet (cd.origs r q).1 hv0
    ∏ i : Fin net.numVerts,
      net.table i (fun q' => Sum.elim (fun e => False.elim (by have he := e.2; have h0 := (ctx.hNR_spec _ hv0).2.2.1; dsimp [net] at he; omega))
        (cd.extOrig intA r q) (net.wire i q'))

private abbrev origProd (intA : cd.IntT) (privO : cd.PrivOT) (r : Fin cd.m) (q : Fin (cd.nO r)) : ZMod p :=
  cd.origProdAt intA r q (privO r q)

private def auxProdAt (intA : cd.IntT) (r : Fin cd.m) (a : Fin (cd.nA r))
    (σ : Fin (ctx.auxNet (cd.auxs r a)).numIntEdges → Bool) : ZMod p :=
  let net := ctx.auxNet (cd.auxs r a)
  ∏ i : Fin net.numVerts, net.table i (fun q' => Sum.elim σ (cd.extAux intA r a) (net.wire i q'))

private abbrev auxProd (intA : cd.IntT) (privA : cd.PrivAT) (r : Fin cd.m) (a : Fin (cd.nA r)) : ZMod p :=
  cd.auxProdAt intA r a (privA r a)

private noncomputable def pktProd (d : cd.Dom) (k : Fin ctx.N_pkt) : ZMod p :=
  ∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q => cd.embed d (ctx.memVertWire cd.x k i.1 q))

private lemma range234_eq_one (d : cd.Dom) (v : Fin ctx.V_tot) (hnv1 : ¬ v.1 < ctx.N_pkt * ctx.M_V) :
    ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q)) = 1 := by
  have hval := cd.validBit_eq_true
  unfold vertTable; rw [dif_neg hnv1]
  by_cases h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
  · rw [dif_pos h2]
    simp only [vertWire, hnv1, h2, dite_false, dite_true, Sum.elim_inl, hval, Bool.true_and, cd.embed_pin]
    simp
  · rw [dif_neg h2]
    by_cases h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
    · rw [dif_pos h3]
      by_cases hp : ctx.privActive cd.x (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) = true
      · rw [dif_pos hp]
      · rw [dif_neg hp]
        simp only [vertWire, hnv1, h2, h3, dite_false, dite_true, Sum.elim_inl]
        let e := ctx.ePriv (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2)
        have hlt := ctx.ePriv_lt_bound (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2)
        have hME : 0 < ctx.M_E := lt_of_le_of_lt (Nat.zero_le _) (ctx.vKillPrivE v h3 h2).2
        have hnf : ¬ cd.isFree e := by
          unfold isFree; rw [dif_pos hlt]
          have hpair : ctx.privActive cd.x
              ⟨e.1 / ctx.M_E, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
              ⟨e.1 % ctx.M_E, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hlt; omega)⟩ =
              ctx.privActive cd.x (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) := by
            congr 1
            · exact Fin.ext (by dsimp [e, ePriv]; rw [mul_comm, Nat.mul_add_div hME, Nat.div_eq_of_lt (ctx.vKillPrivE v h3 h2).2, add_zero])
            · exact Fin.ext (by dsimp [e, ePriv]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ctx.vKillPrivE v h3 h2).2])
          exact fun h => hp (hpair.symm.trans h)
        have hfv : cd.forcedVal e = false := by unfold forcedVal; rw [dif_pos hlt]
        change (if cd.embed d e == false then (1 : ZMod p) else 0) = 1
        rw [cd.embed_nonfree d e hnf, hfv]; simp
    · rw [dif_neg h3]
      by_cases hb : ctx.bundleActive cd.x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) = true
      · rw [dif_pos hb]
      · rw [dif_neg hb]
        simp only [vertWire, hnv1, h2, h3, dite_false, Sum.elim_inl]
        let e := ctx.eBundle (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3)
        have hge := ctx.eBundle_ge_bound (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3)
        have hge1 : ¬ e.1 < ctx.N_pkt * ctx.M_E := by
          have : ctx.N_pkt * ctx.M_E ≤ ctx.N_pkt * (ctx.M_E + ctx.M_ext) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hge2 : ¬ e.1 < ctx.N_pkt * (ctx.M_E + ctx.M_ext) := by omega
        have hnf : ¬ cd.isFree e := by
          unfold isFree; rw [dif_neg hge1, dif_neg hge2]
          have hsub : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) = (ctx.vKillBundK v h3).1 * ctx.M_W + (ctx.vKillBundOff v h3).1 := by
            dsimp [e, eBundle]; omega
          have hidx_e : e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext) < ctx.N_pkt * ctx.M_W := by
            have : ctx.E_tot = ctx.N_pkt * (ctx.M_E + ctx.M_ext) + ctx.N_pkt * ctx.M_W := by unfold E_tot; ring
            have := e.2; omega
          have hpair : ctx.bundleActive cd.x
              ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) / ctx.M_W, Nat.div_lt_of_lt_mul (by rw [mul_comm ctx.M_W ctx.N_pkt]; exact hidx_e)⟩
              ⟨(e.1 - ctx.N_pkt * (ctx.M_E + ctx.M_ext)) % ctx.M_W, Nat.mod_lt _ ctx.hMW1⟩ =
              ctx.bundleActive cd.x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) := by
            congr 1
            · exact Fin.ext (by dsimp; rw [hsub, mul_comm, Nat.mul_add_div ctx.hMW1, Nat.div_eq_of_lt (ctx.vKillBundOff v h3).2, add_zero])
            · exact Fin.ext (by dsimp; rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ctx.vKillBundOff v h3).2])
          exact fun h => hb (hpair.symm.trans h)
        have hfv : cd.forcedVal e = false := by unfold forcedVal; rw [dif_neg hge1, dif_neg hge2]
        change (if cd.embed d e == false then (1 : ZMod p) else 0) = 1
        rw [cd.embed_nonfree d e hnf, hfv]; simp

private lemma r1_prod_reindex (d : cd.Dom) :
    (∏ v : Fin ctx.V_tot,
      ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q))) =
      ∏ k : Fin ctx.N_pkt, cd.pktProd d k := by
  have hsub : (∏ v : Fin ctx.V_tot,
      ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q))) =
      ∏ v ∈ Finset.univ.filter (fun v : Fin ctx.V_tot => v.1 < ctx.N_pkt * ctx.M_V),
        ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q)) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
    exact cd.range234_eq_one d v (by simpa using hnot)
  rw [hsub]
  unfold pktProd
  rw [← Fintype.prod_prod_type']
  symm
  refine Finset.prod_bij
    (fun (ki : Fin ctx.N_pkt × Fin ctx.M_V) _ =>
      (⟨ki.1.1 * ctx.M_V + ki.2.1, by
        have h1 : ki.1.1 * ctx.M_V + ki.2.1 < ctx.N_pkt * ctx.M_V := by
          have : (ki.1.1 + 1) * ctx.M_V ≤ ctx.N_pkt * ctx.M_V := Nat.mul_le_mul_right _ ki.1.2
          rw [add_mul, one_mul] at this; have := ki.2.2; omega
        have h2 : ctx.N_pkt * ctx.M_V ≤ ctx.V_tot := Nat.mul_le_mul_left _ (by omega)
        omega⟩ : Fin ctx.V_tot)) ?_ ?_ ?_ ?_
  · intro ⟨k, i⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    have : (k.1 + 1) * ctx.M_V ≤ ctx.N_pkt * ctx.M_V := Nat.mul_le_mul_right _ k.2
    rw [add_mul, one_mul] at this; have := i.2; omega
  · intro ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ heq
    have hv := congrArg Fin.val heq; dsimp only at hv
    have hki := mul_add_inj i₁.2 i₂.2 hv
    exact Prod.ext (Fin.ext hki.1) (Fin.ext hki.2)
  · intro v hv
    have hv1 : v.1 < ctx.N_pkt * ctx.M_V := (Finset.mem_filter.mp hv).2
    have hMV : 0 < ctx.M_V := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv1; omega
    refine ⟨(ctx.vMemK v hv1, ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩), Finset.mem_univ _, ?_⟩
    apply Fin.ext; dsimp [vMemK]; rw [mul_comm]; exact Nat.div_add_mod v.1 ctx.M_V
  · intro ⟨k, i⟩ _
    have hMV : 0 < ctx.M_V := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 : k.1 * ctx.M_V + i.1 < ctx.N_pkt * ctx.M_V := by
      have : (k.1 + 1) * ctx.M_V ≤ ctx.N_pkt * ctx.M_V := Nat.mul_le_mul_right _ k.2
      rw [add_mul, one_mul] at this; have := i.2; omega
    have h1V : k.1 * ctx.M_V + i.1 < ctx.V_tot :=
      lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
    have hk' : ctx.vMemK ⟨k.1 * ctx.M_V + i.1, h1V⟩ h1 = k :=
      Fin.ext (by dsimp [vMemK]; rw [mul_comm, Nat.mul_add_div hMV, Nat.div_eq_of_lt i.2, add_zero])
    have hi' : (k.1 * ctx.M_V + i.1) % ctx.M_V = i.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    unfold vertTable; rw [dif_pos h1]
    dsimp only
    have hwire_eq : ∀ (k₁ k₂ : Fin ctx.N_pkt) (i₁ i₂ : ℕ) (hk : k₁ = k₂) (hi : i₁ = i₂)
        (v : Fin ctx.V_tot) (hv1 : v.1 < ctx.N_pkt * ctx.M_V)
        (hvk : ctx.vMemK v hv1 = k₁) (hvi : v.1 % ctx.M_V = i₁),
        ctx.memVertTable cd.x k₂ i₂ (fun q => cd.embed d (ctx.memVertWire cd.x k₂ i₂ q)) =
        ctx.memVertTable cd.x (ctx.vMemK v hv1) (v.1 % ctx.M_V)
          (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v ⟨q.1, (by simp only [vertDeg, hv1, dite_true] : ctx.vertDeg cd.x v = ctx.memVertDeg cd.x (ctx.vMemK v hv1) (v.1 % ctx.M_V)).symm ▸ q.2⟩)) := by
      intro k₁ k₂ i₁ i₂ hk hi v hv1 hvk hvi
      subst hk; subst hi; subst hvk; subst hvi
      congr 1; funext q; unfold vertWire; rw [dif_pos hv1]; rfl
    exact hwire_eq _ k _ i.1 hk' hi' _ h1 rfl rfl

private lemma pktProd_orig (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom)
    (r : Fin cd.m) (q : Fin (cd.nO r)) :
    cd.pktProd d ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩ =
      cd.origProd d.1 d.2.1 r q := by
  have hval := cd.validBit_eq_true
  let k : Fin ctx.N_pkt := ⟨cd.origPos r q, lt_of_lt_of_le (cd.origPos_spec r q).1 hlen⟩
  have fo := cd.orig_fields r q k rfl
  have hhv : ctx.pktVal cd.x k 3 < ctx.H := by rw [fo.2.2.2.1]; exact (cd.origs r q).1.2
  have hport_ext : ∀ (p' : Fin (ctx.localDeg (cd.origs r q).1)),
      let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
      cd.embed d ⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ = cd.extOrig d.1 r q p' := by
    intro p' pExt
    have hpr := cd.portRoute_orig hlen r q p'
    unfold extOrig
    cases hw : cd.origWire r q p' with
    | inl bo =>
      rcases bo with ⟨b, off⟩
      rw [hw] at hpr
      have he_eq : (⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ : Fin ctx.E_tot) =
          ctx.eBundle ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
            ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩ := Fin.ext hpr.2.2
      rw [he_eq]; exact cd.embed_int hlen d r b off
    | inr bo =>
      rcases bo with ⟨b, off⟩
      rw [hw] at hpr
      have he_eq : (⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ : Fin ctx.E_tot) =
          ctx.ePin k pExt := Fin.ext hpr.2.2.1
      rw [he_eq, cd.embed_pin, if_pos hpr.2.1, hpr.2.2.2]
  unfold pktProd origProd origProdAt
  by_cases hv0 : (cd.origs r q).1.1 = 0
  · rw [dif_pos hv0]
    have hkv0 : ctx.pktVal cd.x k 3 = 0 := by rw [fo.2.2.2.1]; exact hv0
    have hnVr_le : ctx.nV_r ≤ ctx.M_V := le_max_left _ _
    have hcut : (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) =
        ∏ i : Fin ctx.nV_r, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q')) := by
      rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun i : Fin ctx.M_V => i.1 < ctx.nV_r)) (Finset.filter_subset _ _)]
      · symm
        refine Finset.prod_bij (fun (i : Fin ctx.nV_r) _ => (⟨i.1, lt_of_lt_of_le i.2 hnVr_le⟩ : Fin ctx.M_V))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · intro i _ hnot
        have hni : ¬ i.1 < ctx.nV_r := by simpa using hnot
        unfold memVertTable; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_pos hkv0, dif_neg hni]
    change (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) = _
    rw [hcut]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold memVertTable; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_pos hkv0, dif_pos i.2]
    dsimp only
    rw [cd.rootVertTable_orig hlen r q hv0 i]
    dsimp only
    refine congrArg (fun (b : Bool) => if b then (1 : ZMod p) else 0) (congrFun (congrArg (Fin.foldl ctx.g_tab _) ?_) ctx.tabOut)
    funext j
    by_cases h0 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w + 3
    · rw [dif_pos h0, dif_pos h0]
      by_cases h1 : j.1 < Nat.clog 2 (ctx.numPos0 + 1)
      · rw [dif_pos h1, dif_pos h1]
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.s_exp
        · rw [dif_pos h2, dif_pos h2]
        · rw [dif_neg h2, dif_neg h2]
          by_cases h3 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν
          · rw [dif_pos h3, dif_pos h3]
          · rw [dif_neg h3, dif_neg h3]
            by_cases h4 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w
            · rw [dif_pos h4, dif_pos h4]
            · rw [dif_neg h4, dif_neg h4]
              by_cases hq' : j.1 - (Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w) < ctx.deg_r i
              · rw [dif_pos hq', dif_pos hq']
                unfold memVertWire; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_pos hkv0, dif_pos i.2]
                dsimp only
                cases hwr : ctx.wire_r i ⟨j.1 - (Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w), hq'⟩ with
                | inl e' => exact cd.embed_orig hlen d r q hv0 e'
                | inr p' =>
                  have hv0_eq : (cd.origs r q).1 = ctx.v0 := Fin.ext hv0
                  exact hport_ext ⟨p'.1, by rw [hv0_eq]; exact p'.2⟩
              · rw [dif_neg hq', dif_neg hq']
    · rw [dif_neg h0, dif_neg h0]
  · rw [dif_neg hv0]
    have hkv0 : ctx.pktVal cd.x k 3 ≠ 0 := by rw [fo.2.2.2.1]; exact hv0
    have hveq : (⟨ctx.pktVal cd.x k 3, hhv⟩ : Fin ctx.H) = (cd.origs r q).1 := Fin.ext fo.2.2.2.1
    let net := ctx.nonRootNet ⟨ctx.pktVal cd.x k 3, hhv⟩ hkv0
    have hnv_le : net.numVerts ≤ ctx.M_V :=
      le_trans (ctx.hNR_spec _ _).2.1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hcut : (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) =
        ∏ i : Fin net.numVerts, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q')) := by
      rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun i : Fin ctx.M_V => i.1 < net.numVerts)) (Finset.filter_subset _ _)]
      · symm
        refine Finset.prod_bij (fun (i : Fin net.numVerts) _ => (⟨i.1, lt_of_lt_of_le i.2 hnv_le⟩ : Fin ctx.M_V))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · intro i _ hnot
        have hni : ¬ i.1 < net.numVerts := by simpa using hnot
        unfold memVertTable; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_neg hkv0, dif_neg hni]
    change (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) = _
    rw [hcut]
    have htr_prod : ∀ (v₁ v₂ : Fin ctx.H) (he : v₁ = v₂) (h1 : v₁.1 ≠ 0) (h2 : v₂.1 ≠ 0)
        (f1 : Fin (ctx.localDeg v₁) → Bool) (f2 : Fin (ctx.localDeg v₂) → Bool)
        (hf : ∀ (p1 : Fin (ctx.localDeg v₁)) (p2 : Fin (ctx.localDeg v₂)), p1.1 = p2.1 → f1 p1 = f2 p2),
        (∏ i : Fin (ctx.nonRootNet v₁ h1).numVerts,
          (ctx.nonRootNet v₁ h1).table i (fun q' =>
            match (ctx.nonRootNet v₁ h1).wire i q' with
            | Sum.inl e => False.elim (by have := e.2; have h0 := (ctx.hNR_spec v₁ h1).2.2.1; omega)
            | Sum.inr p' => f1 p')) =
        (∏ i : Fin (ctx.nonRootNet v₂ h2).numVerts,
          (ctx.nonRootNet v₂ h2).table i (fun q' =>
            Sum.elim (fun e => False.elim (by have := e.2; have h0 := (ctx.hNR_spec v₂ h2).2.2.1; omega))
              f2 ((ctx.nonRootNet v₂ h2).wire i q'))) := by
      intro v₁ v₂ he h1 h2 f1 f2 hf; subst he
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; funext q'; cases (ctx.nonRootNet v₁ h1).wire i q' with
      | inl e => exact False.elim (by have := e.2; have h0 := (ctx.hNR_spec v₁ h1).2.2.1; omega)
      | inr p' => exact hf p' p' rfl
    rw [← htr_prod ⟨ctx.pktVal cd.x k 3, hhv⟩ (cd.origs r q).1 hveq hkv0 hv0
      (fun p' => cd.extOrig d.1 r q ⟨p'.1, by rw [← hveq]; exact p'.2⟩) (cd.extOrig d.1 r q)
      (fun p1 p2 hp => by congr 1; exact Fin.ext hp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases i with ⟨iv, hi⟩
    unfold memVertTable; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_neg hkv0, dif_pos hi]
    dsimp only
    congr 1; funext q'
    unfold memVertWire; rw [dif_pos hval, dif_pos fo.1, dif_pos hhv, dif_neg hkv0, dif_pos hi]
    dsimp only
    cases hw : net.wire ⟨iv, hi⟩ q' with
    | inl e => exact False.elim (by have he := e.2; have h0 := (ctx.hNR_spec ⟨ctx.pktVal cd.x k 3, hhv⟩ hkv0).2.2.1; dsimp [net] at he; omega)
    | inr p' => exact hport_ext ⟨p'.1, by rw [← hveq]; exact p'.2⟩

private lemma pktProd_aux (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom)
    (r : Fin cd.m) (a : Fin (cd.nA r)) :
    cd.pktProd d ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩ =
      cd.auxProd d.1 d.2.2 r a := by
  have hval := cd.validBit_eq_true
  let k : Fin ctx.N_pkt := ⟨cd.auxPos r a, lt_of_lt_of_le (cd.auxPos_spec r a).1 hlen⟩
  have fa := cd.aux_fields r a k rfl
  have hnt1 : ctx.pktVal cd.x k 0 ≠ 1 := by rw [fa.1]; omega
  have hha : ctx.pktVal cd.x k 3 < ctx.numAuxTypes := by rw [fa.2.2.2]; exact (cd.auxs r a).2
  have haeq : (⟨ctx.pktVal cd.x k 3, hha⟩ : Fin ctx.numAuxTypes) = cd.auxs r a := Fin.ext fa.2.2.2
  have hport_ext : ∀ (p' : Fin (ctx.auxArity (cd.auxs r a))),
      let pExt : Fin ctx.M_ext := ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
      cd.embed d ⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ = cd.extAux d.1 r a p' := by
    intro p' pExt
    have hpr := cd.portRoute_aux hlen r a p'
    unfold extAux
    cases hw : cd.auxWire r a p' with
    | inl bo =>
      rcases bo with ⟨b, off⟩
      rw [hw] at hpr
      have he_eq : (⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ : Fin ctx.E_tot) =
          ctx.eBundle ⟨cd.intPos r b, lt_of_lt_of_le (cd.intPos_spec r b).1 hlen⟩
            ⟨off.1, lt_of_lt_of_le off.2 ((cd.hcells r).2.2.2.2.1 b)⟩ := Fin.ext hpr.2.2
      rw [he_eq]; exact cd.embed_int hlen d r b off
    | inr bo =>
      rcases bo with ⟨b, off⟩
      rw [hw] at hpr
      have he_eq : (⟨(ctx.portRoute cd.x k pExt).2.2.2.1, ctx.portRoute_lt cd.x hval k pExt⟩ : Fin ctx.E_tot) =
          ctx.ePin k pExt := Fin.ext hpr.2.2.1
      rw [he_eq, cd.embed_pin, if_pos hpr.2.1, hpr.2.2.2]
  let net := ctx.auxNet ⟨ctx.pktVal cd.x k 3, hha⟩
  have hnv_le : net.numVerts ≤ ctx.M_V :=
    le_trans (ctx.hAux_spec _).2.2.1 (le_trans (le_max_right _ _) (le_max_right _ _))
  unfold pktProd auxProd auxProdAt
  have hcut : (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) =
      ∏ i : Fin net.numVerts, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q')) := by
    rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun i : Fin ctx.M_V => i.1 < net.numVerts)) (Finset.filter_subset _ _)]
    · symm
      refine Finset.prod_bij (fun (i : Fin net.numVerts) _ => (⟨i.1, lt_of_lt_of_le i.2 hnv_le⟩ : Fin ctx.M_V))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · intro i _ hnot
      have hni : ¬ i.1 < net.numVerts := by simpa using hnot
      unfold memVertTable; rw [dif_pos hval, dif_neg hnt1, dif_pos fa.1, dif_pos hha, dif_neg hni]
  change (∏ i : Fin ctx.M_V, ctx.memVertTable cd.x k i.1 (fun q' => cd.embed d (ctx.memVertWire cd.x k i.1 q'))) = _
  rw [hcut]
  have htr_aux : ∀ (a₁ a₂ : Fin ctx.numAuxTypes) (he : a₁ = a₂)
      (e1 : Fin (ctx.auxNet a₁).numIntEdges → Bool) (e2 : Fin (ctx.auxNet a₂).numIntEdges → Bool)
      (f1 : Fin (ctx.auxArity a₁) → Bool) (f2 : Fin (ctx.auxArity a₂) → Bool)
      (hef : ∀ x1 x2, x1.1 = x2.1 → e1 x1 = e2 x2)
      (hff : ∀ p1 p2, p1.1 = p2.1 → f1 p1 = f2 p2),
      (∏ i : Fin (ctx.auxNet a₁).numVerts,
        (ctx.auxNet a₁).table i (fun q' => Sum.elim e1 f1 ((ctx.auxNet a₁).wire i q'))) =
      (∏ i : Fin (ctx.auxNet a₂).numVerts,
        (ctx.auxNet a₂).table i (fun q' => Sum.elim e2 f2 ((ctx.auxNet a₂).wire i q'))) := by
    intro a₁ a₂ he e1 e2 f1 f2 hef hff; subst he
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; funext q'; cases (ctx.auxNet a₁).wire i q' with
    | inl e' => exact hef e' e' rfl
    | inr p' => exact hff p' p' rfl
  rw [← htr_aux ⟨ctx.pktVal cd.x k 3, hha⟩ (cd.auxs r a) haeq
    (fun e' => d.2.2 r a ⟨e'.1, by rw [← haeq]; exact e'.2⟩) (d.2.2 r a)
    (fun p' => cd.extAux d.1 r a ⟨p'.1, by rw [← haeq]; exact p'.2⟩) (cd.extAux d.1 r a)
    (fun _ _ h => congrArg (d.2.2 r a) (Fin.ext h)) (fun _ _ h => congrArg (cd.extAux d.1 r a) (Fin.ext h))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases i with ⟨iv, hi⟩
  unfold memVertTable; rw [dif_pos hval, dif_neg hnt1, dif_pos fa.1, dif_pos hha, dif_pos hi]
  dsimp only
  congr 1; funext q'
  unfold memVertWire; rw [dif_pos hval, dif_neg hnt1, dif_pos fa.1, dif_pos hha, dif_pos hi]
  dsimp only
  cases hw : net.wire ⟨iv, hi⟩ q' with
  | inl e' => exact cd.embed_aux hlen d r a ⟨e'.1, by rw [← haeq]; exact e'.2⟩
  | inr p' => exact hport_ext ⟨p'.1, by rw [← haeq]; exact p'.2⟩

private lemma prod_factor (hlen : cd.allPkts.length ≤ ctx.N_pkt) (d : cd.Dom) :
    (∏ v : Fin ctx.V_tot,
      ctx.vertTable cd.x v (fun q => Sum.elim (cd.embed d) Fin.elim0 (ctx.vertWire cd.x v q))) =
    (∏ r : Fin cd.m, (∏ q : Fin (cd.nO r), cd.origProd d.1 d.2.1 r q) *
                      (∏ a : Fin (cd.nA r), cd.auxProd d.1 d.2.2 r a)) := by
  have hval := cd.validBit_eq_true
  rw [cd.r1_prod_reindex d]
  have hpkt_other : ∀ k : Fin ctx.N_pkt, ctx.pktVal cd.x k 0 ≠ 1 → ctx.pktVal cd.x k 0 ≠ 3 → cd.pktProd d k = 1 := by
    intro k h1 h3
    unfold pktProd; apply Finset.prod_eq_one; intro i _
    unfold memVertTable; rw [dif_pos hval, dif_neg h1, dif_neg h3]
  let S1 := Finset.univ.filter fun k : Fin ctx.N_pkt => ctx.pktVal cd.x k 0 = 1
  let S3 := Finset.univ.filter fun k : Fin ctx.N_pkt => ctx.pktVal cd.x k 0 = 3
  have hdisj : Disjoint S1 S3 := Finset.disjoint_filter.mpr fun k _ h1 h3 => by omega
  have hsplit_k : (∏ k : Fin ctx.N_pkt, cd.pktProd d k) = (∏ k ∈ S1, cd.pktProd d k) * (∏ k ∈ S3, cd.pktProd d k) := by
    rw [← Finset.prod_union hdisj]
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun k _ hnot => ?_
    simp only [S1, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact hpkt_other k hnot.1 hnot.2
  have hS1 : (∏ k ∈ S1, cd.pktProd d k) = ∏ r : Fin cd.m, ∏ q : Fin (cd.nO r), cd.origProd d.1 d.2.1 r q := by
    rw [show (∏ r : Fin cd.m, ∏ q : Fin (cd.nO r), cd.origProd d.1 d.2.1 r q) =
        ∏ rq : (Σ r : Fin cd.m, Fin (cd.nO r)), cd.origProd d.1 d.2.1 rq.1 rq.2 from
        (Fintype.prod_sigma (fun rq : Σ r : Fin cd.m, Fin (cd.nO r) => cd.origProd d.1 d.2.1 rq.1 rq.2)).symm]
    symm
    refine Finset.prod_bij
      (fun (rq : Σ r : Fin cd.m, Fin (cd.nO r)) _ =>
        (⟨cd.origPos rq.1 rq.2, lt_of_lt_of_le (cd.origPos_spec rq.1 rq.2).1 hlen⟩ : Fin ctx.N_pkt)) ?_ ?_ ?_ ?_
    · intro ⟨r, q⟩ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cd.tag_eq_1_iff _).mpr ⟨r, q, rfl⟩⟩
    · intro ⟨r₁, q₁⟩ _ ⟨r₂, q₂⟩ _ h
      obtain ⟨hr, hq⟩ := cd.origPos_inj (congrArg Fin.val h); subst hr; cases eq_of_heq hq; rfl
    · intro k hk
      obtain ⟨r, q, heq⟩ := (cd.tag_eq_1_iff k).mp (Finset.mem_filter.mp hk).2
      exact ⟨⟨r, q⟩, Finset.mem_univ _, Fin.ext heq.symm⟩
    · intro ⟨r, q⟩ _; exact (cd.pktProd_orig hlen d r q).symm
  have hS3 : (∏ k ∈ S3, cd.pktProd d k) = ∏ r : Fin cd.m, ∏ a : Fin (cd.nA r), cd.auxProd d.1 d.2.2 r a := by
    rw [show (∏ r : Fin cd.m, ∏ a : Fin (cd.nA r), cd.auxProd d.1 d.2.2 r a) =
        ∏ ra : (Σ r : Fin cd.m, Fin (cd.nA r)), cd.auxProd d.1 d.2.2 ra.1 ra.2 from
        (Fintype.prod_sigma (fun ra : Σ r : Fin cd.m, Fin (cd.nA r) => cd.auxProd d.1 d.2.2 ra.1 ra.2)).symm]
    symm
    refine Finset.prod_bij
      (fun (ra : Σ r : Fin cd.m, Fin (cd.nA r)) _ =>
        (⟨cd.auxPos ra.1 ra.2, lt_of_lt_of_le (cd.auxPos_spec ra.1 ra.2).1 hlen⟩ : Fin ctx.N_pkt)) ?_ ?_ ?_ ?_
    · intro ⟨r, a⟩ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cd.tag_eq_3_iff _).mpr ⟨r, a, rfl⟩⟩
    · intro ⟨r₁, a₁⟩ _ ⟨r₂, a₂⟩ _ h
      obtain ⟨hr, ha⟩ := cd.auxPos_inj (congrArg Fin.val h); subst hr; cases eq_of_heq ha; rfl
    · intro k hk
      obtain ⟨r, a, heq⟩ := (cd.tag_eq_3_iff k).mp (Finset.mem_filter.mp hk).2
      exact ⟨⟨r, a⟩, Finset.mem_univ _, Fin.ext heq.symm⟩
    · intro ⟨r, a⟩ _; exact (cd.pktProd_aux hlen d r a).symm
  rw [hsplit_k, hS1, hS3, ← Finset.prod_mul_distrib]

private lemma sum_origProdAt_eq (intA : cd.IntT) (r : Fin cd.m) (q : Fin (cd.nO r)) :
    (∑ σ : ((cd.origs r q).1.1 = 0 → Fin ctx.nE_r → Bool), cd.origProdAt intA r q σ) =
      ctx.tableOf cd.D (cd.origs r q).1 (cd.origs r q).2 (cd.extOrig intA r q) := by
  unfold origProdAt
  by_cases hv0 : (cd.origs r q).1.1 = 0
  · simp only [dif_pos hv0]
    have heq_root := congrFun (ctx.hRoot_eval cd.D (cd.origs r q).2)
      (fun p' => cd.extOrig intA r q ⟨p'.1, by rw [show (cd.origs r q).1 = ctx.v0 from Fin.ext hv0]; exact p'.2⟩)
    have htab_eq : ∀ (v₁ v₂ : Fin ctx.H) (he : v₁ = v₂) (ext : Fin (ctx.localDeg v₁) → Bool),
        ctx.tableOf cd.D v₁ (cd.origs r q).2 ext =
          ctx.tableOf cd.D v₂ (cd.origs r q).2 (fun p' => ext ⟨p'.1, by rw [he]; exact p'.2⟩) := by
      intro v₁ v₂ he ext; subst he; rfl
    rw [← htab_eq (cd.origs r q).1 ctx.v0 (Fin.ext hv0) (cd.extOrig intA r q)] at heq_root
    rw [← heq_root]
    unfold TensorNet.eval
    refine Fintype.sum_equiv
      { toFun := fun σ => σ hv0
        invFun := fun τ _ => τ
        left_inv := fun σ => by funext h; rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  · simp only [dif_neg hv0]
    have huniq_t : Unique ((cd.origs r q).1.1 = 0 → Fin ctx.nE_r → Bool) :=
      { default := fun h => False.elim (hv0 h)
        uniq := fun f => funext fun h => False.elim (hv0 h) }
    rw [Fintype.sum_unique]
    have hnr := congrFun ((ctx.hNR_spec (cd.origs r q).1 hv0).2.2.2 cd.D (cd.origs r q).2) (cd.extOrig intA r q)
    rw [← hnr]
    unfold TensorNet.eval
    have huniq_e : Unique (Fin (ctx.nonRootNet (cd.origs r q).1 hv0).numIntEdges → Bool) :=
      { default := fun e => False.elim (by have := e.2; have h0 := (ctx.hNR_spec _ hv0).2.2.1; omega)
        uniq := fun f => funext fun e => False.elim (by have := e.2; have h0 := (ctx.hNR_spec _ hv0).2.2.1; omega) }
    rw [Fintype.sum_unique]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; funext q'
    cases (ctx.nonRootNet (cd.origs r q).1 hv0).wire i q' with
    | inl e => exact False.elim (by have := e.2; have h0 := (ctx.hNR_spec _ hv0).2.2.1; omega)
    | inr _ => rfl

private lemma sum_pi_prod_prod {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    {γ : (a : α) → β a → Type*} [∀ a b, Fintype (γ a b)] {R : Type*} [CommSemiring R]
    (f : ∀ (a : α) (b : β a), γ a b → R) :
    (∑ g : (a : α) → (b : β a) → γ a b, ∏ a : α, ∏ b : β a, f a b (g a b)) =
      ∏ a : α, ∏ b : β a, ∑ x : γ a b, f a b x := by
  have h1 : ∀ a : α, (∏ b : β a, ∑ x : γ a b, f a b x) =
      ∑ h : (b : β a) → γ a b, ∏ b : β a, f a b (h b) := fun a => Fintype.prod_sum (f a)
  have h2 := @Fintype.prod_sum α R _ _ _ (fun a => (b : β a) → γ a b) (fun a => inferInstance)
    (fun a h => ∏ b : β a, f a b (h b))
  symm
  calc (∏ a : α, ∏ b : β a, ∑ x : γ a b, f a b x)
      = ∏ a : α, ∑ h : (b : β a) → γ a b, ∏ b : β a, f a b (h b) :=
          Finset.prod_congr rfl fun a _ => h1 a
    _ = ∑ g : (a : α) → (b : β a) → γ a b, ∏ a : α, ∏ b : β a, f a b (g a b) := by
          convert h2 using 0

/-- Main Section 3 evaluation identity: `(ctx.cellEvalNet cd.x).eval Fin.elim0` equals the
product of the `cd.m` cell contractions at `cd.ζ`. -/
private lemma cellEvalNet_eval_eq (hlen : cd.allPkts.length ≤ ctx.N_pkt) :
    (ctx.cellEvalNet cd.x).eval Fin.elim0 =
      ∏ r : Fin cd.m,
        ∑ intA : (b : Fin (cd.nI r)) → Fin (cd.intW r b) → Bool,
          (∏ q : Fin (cd.nO r),
            let vx := cd.origs r q
            ctx.tableOf cd.D vx.1 vx.2 fun p' =>
              match cd.origWire r q p' with
              | Sum.inl ⟨b, off⟩ => intA b off
              | Sum.inr ⟨b, off⟩ => cd.ζ b off) *
          (∏ a : Fin (cd.nA r),
            ctx.auxTable (cd.auxs r a) fun p' =>
              match cd.auxWire r a p' with
              | Sum.inl ⟨b, off⟩ => intA b off
              | Sum.inr ⟨b, off⟩ => cd.ζ b off) := by
  rw [cd.eval_eq_sum_dom hlen]
  simp_rw [cd.prod_factor hlen]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ intA : cd.IntT,
      (∑ pa : cd.PrivOT × cd.PrivAT,
        ∏ r : Fin cd.m, (∏ q : Fin (cd.nO r), cd.origProd intA pa.1 r q) * (∏ a : Fin (cd.nA r), cd.auxProd intA pa.2 r a)) =
      ∏ r : Fin cd.m,
        (∏ q : Fin (cd.nO r), ctx.tableOf cd.D (cd.origs r q).1 (cd.origs r q).2 (cd.extOrig intA r q)) *
        (∏ a : Fin (cd.nA r), ctx.auxTable (cd.auxs r a) (cd.extAux intA r a)) := by
    intro intA
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · unfold origProd
      rw [sum_pi_prod_prod (fun r q σ => cd.origProdAt intA r q σ)]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun q _ => cd.sum_origProdAt_eq intA r q
    · unfold auxProd
      rw [sum_pi_prod_prod (fun r a σ => cd.auxProdAt intA r a σ)]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun a _ =>
        congrFun (ctx.hAux_spec (cd.auxs r a)).2.1 (cd.extAux intA r a)
  simp_rw [hinner]
  exact (Fintype.prod_sum fun (r : Fin cd.m) (intA_r : (b : Fin (cd.nI r)) → Fin (cd.intW r b) → Bool) =>
    (∏ q : Fin (cd.nO r),
      ctx.tableOf cd.D (cd.origs r q).1 (cd.origs r q).2 fun p' =>
        match cd.origWire r q p' with
        | Sum.inl ⟨b, off⟩ => intA_r b off
        | Sum.inr ⟨b, off⟩ => cd.ζ b off) *
    (∏ a : Fin (cd.nA r),
      ctx.auxTable (cd.auxs r a) fun p' =>
        match cd.auxWire r a p' with
        | Sum.inl ⟨b, off⟩ => intA_r b off
        | Sum.inr ⟨b, off⟩ => cd.ζ b off)).symm

end ChunkData

/-! ## Section 4: Fan-in-2 Boolean Circuit Compilation of `cellEvalNet` & Volume Bound -/

private abbrev K_sz : ℕ :=
  ctx.M_V + ctx.M_E + ctx.M_ext + ctx.M_W + ctx.H + ctx.S + ctx.numAuxTypes + ctx.g_tab + ctx.w + ctx.pBits

private abbrev w2 : ℕ := ctx.w + 2

private lemma K_sz_bounds :
    4 ≤ ctx.w ∧ ctx.w ≤ ctx.K_sz ∧ 1 ≤ ctx.K_sz ∧ 1 ≤ ctx.pBits ∧
    ctx.M_V ≤ ctx.K_sz ∧ ctx.M_E ≤ ctx.K_sz ∧ ctx.M_ext ≤ ctx.K_sz ∧
    ctx.M_W ≤ ctx.K_sz ∧ ctx.H ≤ ctx.K_sz ∧ ctx.S ≤ ctx.K_sz ∧
    ctx.numAuxTypes ≤ ctx.K_sz ∧ ctx.g_tab ≤ ctx.K_sz ∧ ctx.pBits ≤ ctx.K_sz ∧
    ctx.eBits ≤ 3 * ctx.N_pkt * ctx.K_sz := by
  have h1 := ctx.hw
  have h2 : ctx.eBits ≤ ctx.E_tot := ctx.eBits_le_E_tot
  have h3 : ctx.E_tot ≤ 3 * ctx.N_pkt * ctx.K_sz := by
    unfold E_tot K_sz
    have hsum : ctx.M_E + ctx.M_ext + ctx.M_W ≤ 3 * (ctx.M_V + ctx.M_E + ctx.M_ext + ctx.M_W + ctx.H + ctx.S + ctx.numAuxTypes + ctx.g_tab + ctx.w + ctx.pBits) := by omega
    calc ctx.N_pkt * (ctx.M_E + ctx.M_ext + ctx.M_W)
        ≤ ctx.N_pkt * (3 * (ctx.M_V + ctx.M_E + ctx.M_ext + ctx.M_W + ctx.H + ctx.S + ctx.numAuxTypes + ctx.g_tab + ctx.w + ctx.pBits)) :=
          Nat.mul_le_mul_left _ hsum
      _ = 3 * ctx.N_pkt * (ctx.M_V + ctx.M_E + ctx.M_ext + ctx.M_W + ctx.H + ctx.S + ctx.numAuxTypes + ctx.g_tab + ctx.w + ctx.pBits) := by ring
  unfold K_sz pBits at *
  dsimp only at *
  refine ⟨h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma M_ext_lt_pow_w2 : ctx.M_ext < 2 ^ ctx.w2 := by
  unfold M_ext w2
  rw [pow_add, show 2 ^ 2 = 4 by norm_num]
  have := ctx.huw; have := ctx.hAuxAw; omega

private lemma w_lt_pow_w : ctx.w < 2 ^ ctx.w := by
  have : ∀ n : ℕ, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  exact this ctx.w

private lemma eval_input (c : BCirc ctx.ℓ) (x : Fin ctx.ℓ → Bool) (i : Fin ctx.ℓ) :
    c.eval x i.1 = x i := by
  have e0 : (BCirc.empty ctx.ℓ).Ext c := ⟨c.gates, by simp [BCirc.empty]⟩
  rw [e0.eval_mono x i.1 (by simp [BCirc.empty, BCirc.len]), BCirc.empty_eval_input]

private lemma eval_false (c : BCirc ctx.ℓ) (x : Fin ctx.ℓ → Bool) :
    c.eval x ctx.ℓ = false := by
  have e0 : (BCirc.empty ctx.ℓ).Ext c := ⟨c.gates, by simp [BCirc.empty]⟩
  rw [e0.eval_mono x ctx.ℓ (by simp [BCirc.empty, BCirc.len]), BCirc.empty_eval_false]

private def pktWireVec (k : Fin ctx.N_pkt) (f : Fin 10) : Fin ctx.w → ℕ :=
  fun b => (ctx.pktWire k f b).1

private lemma pktWireVec_lt (c : BCirc ctx.ℓ) (k : Fin ctx.N_pkt) (f : Fin 10) (b : Fin ctx.w) :
    ctx.pktWireVec k f b < ctx.ℓ + 1 + c.len := by
  have := (ctx.pktWire k f b).2; unfold pktWireVec; omega

private lemma bitsToNat_pktWireVec (c : BCirc ctx.ℓ) (x : Fin ctx.ℓ → Bool)
    (k : Fin ctx.N_pkt) (f : Fin 10) :
    bitsToNat (fun b : Fin ctx.w => c.eval x (ctx.pktWireVec k f b)) = ctx.pktVal x k f := by
  unfold pktVal pktBit pktWireVec
  congr 1; funext b; exact ctx.eval_input c x (ctx.pktWire k f b)

private def extVecW2 (v : Fin ctx.w → ℕ) : Fin ctx.w2 → ℕ :=
  fun b => if h : b.1 < ctx.w then v ⟨b.1, h⟩ else ctx.ℓ

private lemma extVecW2_lt {c : BCirc ctx.ℓ} {v : Fin ctx.w → ℕ}
    (hv : ∀ b : Fin ctx.w, v b < ctx.ℓ + 1 + c.len) (b : Fin ctx.w2) :
    ctx.extVecW2 v b < ctx.ℓ + 1 + c.len := by
  unfold extVecW2; split_ifs with h
  · exact hv ⟨b.1, h⟩
  · omega

private lemma bitsToNat_extVecW2 (c : BCirc ctx.ℓ) (x : Fin ctx.ℓ → Bool) (v : Fin ctx.w → ℕ) :
    bitsToNat (fun b : Fin ctx.w2 => c.eval x (ctx.extVecW2 v b)) =
      bitsToNat (fun b : Fin ctx.w => c.eval x (v b)) := by
  have hlt : bitsToNat (fun b : Fin ctx.w => c.eval x (v b)) < 2 ^ ctx.w2 := by
    have h1 := bitsToNat_lt (fun b : Fin ctx.w => c.eval x (v b))
    have h2 : 2 ^ ctx.w ≤ 2 ^ ctx.w2 := Nat.pow_le_pow_right (by norm_num) (by unfold w2; omega)
    omega
  rw [← bitsToNat_resize (fun b : Fin ctx.w => c.eval x (v b)) hlt]
  congr 1; funext b; unfold extVecW2
  split_ifs with h
  · rfl
  · exact ctx.eval_false c x

private def constBitW (wTrue : ℕ) (b : Bool) : ℕ :=
  if b then wTrue else ctx.ℓ

private lemma constBitW_lt {c : BCirc ctx.ℓ} {wTrue : ℕ} (hT : wTrue < ctx.ℓ + 1 + c.len) (b : Bool) :
    ctx.constBitW wTrue b < ctx.ℓ + 1 + c.len := by
  unfold constBitW; cases b <;> simp <;> omega

private lemma eval_constBitW {c : BCirc ctx.ℓ} {wTrue : ℕ}
    (evT : ∀ x, c.eval x wTrue = true) (x : Fin ctx.ℓ → Bool) (b : Bool) :
    c.eval x (ctx.constBitW wTrue b) = b := by
  unfold constBitW; cases b
  · simp [ctx.eval_false c x]
  · simp [evT x]

private def constVecW (wTrue n val : ℕ) : Fin n → ℕ :=
  fun i => ctx.constBitW wTrue (Nat.testBit val i.1)

private lemma constVecW_lt {c : BCirc ctx.ℓ} {wTrue : ℕ} (hT : wTrue < ctx.ℓ + 1 + c.len) (n val : ℕ) (i : Fin n) :
    ctx.constVecW wTrue n val i < ctx.ℓ + 1 + c.len :=
  ctx.constBitW_lt hT _

private lemma eval_constVecW {c : BCirc ctx.ℓ} {wTrue : ℕ}
    (evT : ∀ x, c.eval x wTrue = true) (x : Fin ctx.ℓ → Bool) (n val : ℕ) (i : Fin n) :
    c.eval x (ctx.constVecW wTrue n val i) = Nat.testBit val i.1 :=
  ctx.eval_constBitW evT x _

private lemma bitsToNat_constVecW {c : BCirc ctx.ℓ} {wTrue : ℕ}
    (evT : ∀ x, c.eval x wTrue = true) (x : Fin ctx.ℓ → Bool) (n val : ℕ) (hval : val < 2 ^ n) :
    bitsToNat (fun i : Fin n => c.eval x (ctx.constVecW wTrue n val i)) = val := by
  have h : (fun i : Fin n => c.eval x (ctx.constVecW wTrue n val i)) = fun i : Fin n => Nat.testBit val i.1 :=
    funext fun i => ctx.eval_constVecW evT x n val i
  rw [h]; exact bitsToNat_testBit n val hval

private def fin8ToA (idx : Fin 8) : Fin 3 → Bool := fun q => Nat.testBit idx.1 q.1

private def aToFin8 (a : Fin 3 → Bool) : Fin 8 := ⟨bitsToNat a, bitsToNat_lt a⟩

private lemma fin8ToA_aToFin8 (a : Fin 3 → Bool) : fin8ToA (aToFin8 a) = a := by
  funext q
  have h := bitsToNat_testBit 3 (bitsToNat a) (bitsToNat_lt a)
  exact (bitsToNat_eq_iff _ _).mp h q

private lemma foldl_select_unique {m : ℕ} {α : Type} (cond : Fin m → Bool) (val : Fin m → α) (defV : α) :
    (∀ i : Fin m, cond i = true → (∀ j : Fin m, j ≠ i → cond j = false) →
      Fin.foldl m (fun acc k => if cond k then val k else acc) defV = val i) ∧
    ((∀ i : Fin m, cond i = false) →
      Fin.foldl m (fun acc k => if cond k then val k else acc) defV = defV) := by
  constructor
  · intro i hi huniq
    have hgen : ∀ (k : ℕ) (hk : k ≤ m), i.1 < k →
        Fin.foldl k (fun acc (r : Fin k) =>
          if cond ⟨r.1, lt_of_lt_of_le r.2 hk⟩ then val ⟨r.1, lt_of_lt_of_le r.2 hk⟩ else acc) defV = val i := by
      intro k
      induction k with
      | zero => intro _ hlt; omega
      | succ k ih =>
        intro hk hlt
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_last, Fin.val_castSucc]
        by_cases heq : i.1 = k
        · have hfeq : (⟨k, hk⟩ : Fin m) = i := Fin.ext heq.symm
          rw [hfeq, if_pos hi]
        · have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun h => heq (congrArg Fin.val h).symm
          rw [huniq ⟨k, hk⟩ hne]; simp only [Bool.false_eq_true, ite_false]
          exact ih (by omega) (by omega)
    exact hgen m le_rfl i.2
  · intro hall
    have hgen : ∀ (k : ℕ) (hk : k ≤ m),
        Fin.foldl k (fun acc (r : Fin k) =>
          if cond ⟨r.1, lt_of_lt_of_le r.2 hk⟩ then val ⟨r.1, lt_of_lt_of_le r.2 hk⟩ else acc) defV = defV := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.foldl_succ_last]; simp only [Fin.val_last, Fin.val_castSucc]
        rw [hall ⟨k, hk⟩]; simp only [Bool.false_eq_true, ite_false]
        exact ih (by omega)
    exact hgen m le_rfl

/-- Step 4.1: Build `wValid` computing `ctx.validBit x`. -/
private lemma build_validBit (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true) :
    ∃ (c' : BCirc ctx.ℓ) (wValid : ℕ),
      c0.Ext c' ∧ c'.len ≤ c0.len + 200 * ctx.N_pkt ^ 2 * ctx.K_sz ∧
      wValid < ctx.ℓ + 1 + c'.len ∧ ∀ x, c'.eval x wValid = ctx.validBit x := by
  have hK := ctx.K_sz_bounds
  have hN := ctx.N_pkt_pos
  have h6 := ctx.six_lt_two_pow_w
  -- Clause 1: member uniqueness for tags 1 and 3
  obtain ⟨c1, cl1W, e1, l1, hcl1⟩ :=
    mk_fin_array (Δ := 14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20)) c0
      (P := fun c k₁ w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
        decide (∀ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = ctx.pktVal x k₂ 0 →
          (ctx.pktVal x k₁ 0 = 1 ∨ ctx.pktVal x k₁ 0 = 3) →
          ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)))
      (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
      (fun k₁ ca hea => by
        obtain ⟨cb, innerW, eb, lb, hinner⟩ :=
          mk_fin_array (Δ := 12 * ctx.w + 15) ca
            (P := fun c k₂ w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
              decide (k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = ctx.pktVal x k₂ 0 →
                (ctx.pktVal x k₁ 0 = 1 ∨ ctx.pktVal x k₁ 0 = 3) →
                ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)))
            (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
            (fun k₂ c_i _ => by
              by_cases hne : k₁ = k₂
              · obtain ⟨c', w, e, l, hw, ev⟩ := mk_const c_i true
                exact ⟨c', w, e, by omega, hw, fun x => by rw [ev]; exact (decide_eq_true (fun h => absurd hne h)).symm⟩
              · obtain ⟨c_a, wT0, ea, la, hwT0, evT0⟩ := mk_eqVec c_i (ctx.pktWireVec k₁ 0) (ctx.pktWireVec k₂ 0) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
                obtain ⟨c_b, w1, eb1, lb1, hw1, ev1⟩ := mk_eqConst c_a (ctx.pktWireVec k₁ 0) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
                obtain ⟨c_c, w3, ec1, lc1, hw3, ev3⟩ := mk_eqConst c_b (ctx.pktWireVec k₁ 0) (ctx.pktWireVec_lt _ _ _) 3 (by omega)
                obtain ⟨c_d, wC1, ed1, ld1, hwC1, evC1⟩ := mk_eqVec c_c (ctx.pktWireVec k₁ 1) (ctx.pktWireVec k₂ 1) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
                obtain ⟨c_e, wC2, ee1, le1, hwC2, evC2⟩ := mk_eqVec c_d (ctx.pktWireVec k₁ 2) (ctx.pktWireVec k₂ 2) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
                have hw1_e : w1 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hw1 (by have := ((ec1.trans ed1).trans ee1).le_len; omega)
                have hw3_e : w3 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hw3 (by have := (ed1.trans ee1).le_len; omega)
                obtain ⟨c_f, w13, ef1, lf1, hw13, ev13⟩ := mk_bin c_e (· || ·) w1 w3 hw1_e hw3_e
                have hwT0_f : wT0 < ctx.ℓ + 1 + c_f.len := lt_of_lt_of_le hwT0 (by have := ((((eb1.trans ec1).trans ed1).trans ee1).trans ef1).le_len; omega)
                obtain ⟨c_g, wPrem, eg1, lg1, hwPrem, evPrem⟩ := mk_bin c_f (· && ·) wT0 w13 hwT0_f hw13
                have hwC1_g : wC1 < ctx.ℓ + 1 + c_g.len := lt_of_lt_of_le hwC1 (by have := ((ee1.trans ef1).trans eg1).le_len; omega)
                have hwC2_g : wC2 < ctx.ℓ + 1 + c_g.len := lt_of_lt_of_le hwC2 (by have := (ef1.trans eg1).le_len; omega)
                obtain ⟨c_h, wBoth, eh1, lh1, hwBoth, evBoth⟩ := mk_bin c_g (· && ·) wC1 wC2 hwC1_g hwC2_g
                have hwPrem_h : wPrem < ctx.ℓ + 1 + c_h.len := lt_of_lt_of_le hwPrem (by have := eh1.le_len; omega)
                obtain ⟨c_z, wOut, ez1, lz1, hwOut, evOut⟩ := mk_bin c_h (fun u v => (!u) || (!v)) wPrem wBoth hwPrem_h hwBoth
                let e_all := (((((((ea.trans eb1).trans ec1).trans ed1).trans ee1).trans ef1).trans eg1).trans eh1).trans ez1
                refine ⟨c_z, wOut, e_all, by omega, hwOut, fun x => ?_⟩
                rw [evOut, eh1.eval_mono x wPrem hwPrem, evPrem,
                    ((((eb1.trans ec1).trans ed1).trans ee1).trans ef1).eval_mono x wT0 hwT0, evT0,
                    ev13, ((ec1.trans ed1).trans ee1).eval_mono x w1 hw1, ev1,
                    (ed1.trans ee1).eval_mono x w3 hw3, ev3,
                    evBoth, ((ee1.trans ef1).trans eg1).eval_mono x wC1 hwC1, evC1,
                    (ef1.trans eg1).eval_mono x wC2 hwC2, evC2]
                simp only [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec]
                by_cases hA : ctx.pktVal x k₁ 0 = ctx.pktVal x k₂ 0 <;>
                by_cases hB : ctx.pktVal x k₁ 0 = 1 <;>
                by_cases hC : ctx.pktVal x k₁ 0 = 3 <;>
                by_cases hD : ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 <;>
                by_cases hE : ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2 <;>
                simp [hne, hA, hB, hC, hD, hE])
        obtain ⟨cc, wRow, ec, lc, hwRow, evRow⟩ := mk_andFold cb innerW (fun k₂ => (hinner k₂).1)
        refine ⟨cc, wRow, eb.trans ec, ?_, hwRow, fun x => ?_⟩
        · have : ctx.N_pkt * (12 * ctx.w + 15) + (ctx.N_pkt + 1) ≤ 14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20) := by
            have h1 : ctx.N_pkt * (12 * ctx.w + 15) + ctx.N_pkt = ctx.N_pkt * (12 * ctx.w + 16) := by ring
            have h2 : ctx.N_pkt * (12 * ctx.w + 16) ≤ ctx.N_pkt * (14 * ctx.w + 20) := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        · rw [evRow]; refine decide_eq_decide.mpr ?_
          constructor
          · intro hall k₂; exact of_decide_eq_true ((hinner k₂).2 x ▸ hall k₂)
          · intro hall k₂; rw [(hinner k₂).2 x]; exact decide_eq_true (hall k₂))
  obtain ⟨c1', wCl1, e1', l1', hwCl1, evCl1⟩ := mk_andFold c1 cl1W (fun k₁ => (hcl1 k₁).1)
  -- Clause 2: bundle uniqueness for tag 6
  obtain ⟨c2, cl2W, e2, l2, hcl2⟩ :=
    mk_fin_array (Δ := 14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20)) c1'
      (P := fun c k₁ w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
        decide (∀ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = 6 → ctx.pktVal x k₂ 0 = 6 →
          ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)))
      (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
      (fun k₁ ca _ => by
        obtain ⟨cb, innerW, eb, lb, hinner⟩ :=
          mk_fin_array (Δ := 12 * ctx.w + 15) ca
            (P := fun c k₂ w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
              decide (k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = 6 → ctx.pktVal x k₂ 0 = 6 →
                ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)))
            (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
            (fun k₂ c_i _ => by
              by_cases hne : k₁ = k₂
              · obtain ⟨c', w, e, l, hw, ev⟩ := mk_const c_i true
                exact ⟨c', w, e, by omega, hw, fun x => by rw [ev]; exact (decide_eq_true (fun h => absurd hne h)).symm⟩
              · obtain ⟨c_a, w6a, ea, la, hw6a, ev6a⟩ := mk_eqConst c_i (ctx.pktWireVec k₁ 0) (ctx.pktWireVec_lt _ _ _) 6 h6
                obtain ⟨c_b, w6b, eb1, lb1, hw6b, ev6b⟩ := mk_eqConst c_a (ctx.pktWireVec k₂ 0) (ctx.pktWireVec_lt _ _ _) 6 h6
                obtain ⟨c_c, wC1, ec1, lc1, hwC1, evC1⟩ := mk_eqVec c_b (ctx.pktWireVec k₁ 1) (ctx.pktWireVec k₂ 1) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
                obtain ⟨c_d, wC2, ed1, ld1, hwC2, evC2⟩ := mk_eqVec c_c (ctx.pktWireVec k₁ 2) (ctx.pktWireVec k₂ 2) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
                have hw6a_d : w6a < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hw6a (by have := ((eb1.trans ec1).trans ed1).le_len; omega)
                have hw6b_d : w6b < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hw6b (by have := (ec1.trans ed1).le_len; omega)
                obtain ⟨c_e, w66, ee1, le1, hw66, ev66⟩ := mk_bin c_d (· && ·) w6a w6b hw6a_d hw6b_d
                have hwC1_e : wC1 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hwC1 (by have := (ed1.trans ee1).le_len; omega)
                have hwC2_e : wC2 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hwC2 (by have := ee1.le_len; omega)
                obtain ⟨c_f, wBoth, ef1, lf1, hwBoth, evBoth⟩ := mk_bin c_e (· && ·) wC1 wC2 hwC1_e hwC2_e
                have hw66_f : w66 < ctx.ℓ + 1 + c_f.len := lt_of_lt_of_le hw66 (by have := ef1.le_len; omega)
                obtain ⟨c_z, wOut, ez1, lz1, hwOut, evOut⟩ := mk_bin c_f (fun u v => (!u) || (!v)) w66 wBoth hw66_f hwBoth
                let e_all := (((((ea.trans eb1).trans ec1).trans ed1).trans ee1).trans ef1).trans ez1
                refine ⟨c_z, wOut, e_all, by omega, hwOut, fun x => ?_⟩
                rw [evOut, ef1.eval_mono x w66 hw66, ev66,
                    ((eb1.trans ec1).trans ed1).eval_mono x w6a hw6a, ev6a,
                    (ec1.trans ed1).eval_mono x w6b hw6b, ev6b,
                    evBoth, (ed1.trans ee1).eval_mono x wC1 hwC1, evC1,
                    ee1.eval_mono x wC2 hwC2, evC2]
                simp only [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec]
                by_cases hA : ctx.pktVal x k₁ 0 = 6 <;>
                by_cases hB : ctx.pktVal x k₂ 0 = 6 <;>
                by_cases hD : ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 <;>
                by_cases hE : ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2 <;>
                simp [hne, hA, hB, hD, hE])
        obtain ⟨cc, wRow, ec, lc, hwRow, evRow⟩ := mk_andFold cb innerW (fun k₂ => (hinner k₂).1)
        refine ⟨cc, wRow, eb.trans ec, ?_, hwRow, fun x => ?_⟩
        · have : ctx.N_pkt * (12 * ctx.w + 15) + (ctx.N_pkt + 1) ≤ 14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20) := by
            have h1 : ctx.N_pkt * (12 * ctx.w + 15) + ctx.N_pkt = ctx.N_pkt * (12 * ctx.w + 16) := by ring
            have h2 : ctx.N_pkt * (12 * ctx.w + 16) ≤ ctx.N_pkt * (14 * ctx.w + 20) := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        · rw [evRow]; refine decide_eq_decide.mpr ?_
          constructor
          · intro hall k₂; exact of_decide_eq_true ((hinner k₂).2 x ▸ hall k₂)
          · intro hall k₂; rw [(hinner k₂).2 x]; exact decide_eq_true (hall k₂))
  obtain ⟨c2', wCl2, e2', l2', hwCl2, evCl2⟩ := mk_andFold c2 cl2W (fun k₁ => (hcl2 k₁).1)
  -- Clause 3: internal bundle width ≤ M_W and fanout ≤ 2
  have hT2' : wTrue < ctx.ℓ + 1 + c2'.len := lt_of_lt_of_le hT (by have := (((e1.trans e1').trans e2).trans e2').le_len; omega)
  have evT2' : ∀ x, c2'.eval x wTrue = true := fun x => ((((e1.trans e1').trans e2).trans e2').eval_mono x wTrue hT).trans (evT x)
  obtain ⟨c3, cl3W, e3, l3, hcl3⟩ :=
    mk_fin_array (Δ := 14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20)) c2'
      (P := fun c k₀ w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
        decide (ctx.pktVal x k₀ 0 = 6 → ctx.pktVal x k₀ 3 ≤ ctx.M_W ∧
          (Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
            ctx.pktVal x k_att 0 = 4 ∧ ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
            ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2).card ≤ 2))
      (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
      (fun k₀ ca hea => by
        have hTa : wTrue < ctx.ℓ + 1 + ca.len := lt_of_lt_of_le hT2' (by have := hea.le_len; omega)
        have evTa : ∀ x, ca.eval x wTrue = true := fun x => (hea.eval_mono x wTrue hT2').trans (evT2' x)
        obtain ⟨c_a, w6, ea, la, hw6, ev6⟩ := mk_eqConst ca (ctx.pktWireVec k₀ 0) (ctx.pktWireVec_lt _ _ _) 6 h6
        have hTa1 : wTrue < ctx.ℓ + 1 + c_a.len := lt_of_lt_of_le hTa (by have := ea.le_len; omega)
        have evTa1 : ∀ x, c_a.eval x wTrue = true := fun x => (ea.eval_mono x wTrue hTa).trans (evTa x)
        obtain ⟨c_b, wLe, eb1, lb1, hwLe, evLe⟩ :=
          mk_leVec c_a (ctx.pktWireVec k₀ 3) (ctx.constVecW wTrue ctx.w ctx.M_W)
            (ctx.pktWireVec_lt _ _ _) (ctx.constVecW_lt hTa1 _ _)
        obtain ⟨c_c, matchW, ec1, lc1, hmatch⟩ :=
          mk_fin_array (Δ := 6 * ctx.w + 10) c_b
            (P := fun c k_att w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
              decide (ctx.pktVal x k_att 0 = 4 ∧ ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
                ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2))
            (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
            (fun k_att c_i _ => by
              obtain ⟨c_1, w4, e_1, l_1, hw4, ev4⟩ := mk_eqConst c_i (ctx.pktWireVec k_att 0) (ctx.pktWireVec_lt _ _ _) 4 (by omega)
              obtain ⟨c_2, w1, e_2, l_2, hw1, ev1⟩ := mk_eqVec c_1 (ctx.pktWireVec k_att 1) (ctx.pktWireVec k₀ 1) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
              obtain ⟨c_3, w7, e_3, l_3, hw7, ev7⟩ := mk_eqVec c_2 (ctx.pktWireVec k_att 7) (ctx.pktWireVec k₀ 2) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
              have hw4_3 : w4 < ctx.ℓ + 1 + c_3.len := lt_of_lt_of_le hw4 (by have := (e_2.trans e_3).le_len; omega)
              have hw1_3 : w1 < ctx.ℓ + 1 + c_3.len := lt_of_lt_of_le hw1 (by have := e_3.le_len; omega)
              obtain ⟨c_4, w41, e_4, l_4, hw41, ev41⟩ := mk_bin c_3 (· && ·) w4 w1 hw4_3 hw1_3
              have hw7_4 : w7 < ctx.ℓ + 1 + c_4.len := lt_of_lt_of_le hw7 (by have := e_4.le_len; omega)
              obtain ⟨c_5, wAll, e_5, l_5, hwAll, evAll⟩ := mk_bin c_4 (· && ·) w41 w7 hw41 hw7_4
              refine ⟨c_5, wAll, (((e_1.trans e_2).trans e_3).trans e_4).trans e_5, by omega, hwAll, fun x => ?_⟩
              rw [evAll, ev41, (e_2.trans e_3).eval_mono x w4 hw4, ev4, e_3.eval_mono x w1 hw1, ev1,
                  e_4.eval_mono x w7 hw7, ev7]
              simp only [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec]
              by_cases hA : ctx.pktVal x k_att 0 = 4 <;>
              by_cases hB : ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 <;>
              by_cases hC : ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2 <;>
              simp [hA, hB, hC])
        obtain ⟨c_d, wAt2, ed1, ld1, hwAt2, evAt2⟩ := mk_atMostTwo c_c matchW (fun k_att => (hmatch k_att).1)
        have hwLe_d : wLe < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hwLe (by have := (ec1.trans ed1).le_len; omega)
        obtain ⟨c_e, wBoth, ee1, le1, hwBoth, evBoth⟩ := mk_bin c_d (· && ·) wLe wAt2 hwLe_d hwAt2
        have hw6_e : w6 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hw6 (by have := (((eb1.trans ec1).trans ed1).trans ee1).le_len; omega)
        obtain ⟨c_z, wOut, ez1, lz1, hwOut, evOut⟩ := mk_bin c_e (fun u v => (!u) || v) w6 wBoth hw6_e hwBoth
        let e_all := ((((ea.trans eb1).trans ec1).trans ed1).trans ee1).trans ez1
        refine ⟨c_z, wOut, e_all, ?_, hwOut, fun x => ?_⟩
        · have h1 : ctx.N_pkt * (6 * ctx.w + 10) + 6 * ctx.N_pkt = ctx.N_pkt * (6 * ctx.w + 16) := by ring
          have h2 : ctx.N_pkt * (6 * ctx.w + 16) ≤ ctx.N_pkt * (14 * ctx.w + 20) := Nat.mul_le_mul_left _ (by omega)
          omega
        · rw [evOut, (((eb1.trans ec1).trans ed1).trans ee1).eval_mono x w6 hw6, ev6,
              evBoth, (ec1.trans ed1).eval_mono x wLe hwLe, evLe, evAt2,
              ctx.bitsToNat_pktWireVec, ctx.bitsToNat_constVecW evTa1 x ctx.w ctx.M_W ctx.hMWw,
              ctx.bitsToNat_pktWireVec]
          have hfilt : (Finset.univ.filter fun k_att : Fin ctx.N_pkt => c_c.eval x (matchW k_att) = true) =
              Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
                ctx.pktVal x k_att 0 = 4 ∧ ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
                ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2 := by
            ext k_att; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hmatch k_att).2 x, decide_eq_true_eq]
          rw [hfilt]
          by_cases hA : ctx.pktVal x k₀ 0 = 6 <;>
          by_cases hB : ctx.pktVal x k₀ 3 ≤ ctx.M_W <;>
          by_cases hC : (Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
            ctx.pktVal x k_att 0 = 4 ∧ ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
            ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2).card ≤ 2 <;>
          simp [hA, hB, hC])
  obtain ⟨c3', wCl3, e3', l3', hwCl3, evCl3⟩ := mk_andFold c3 cl3W (fun k₀ => (hcl3 k₀).1)
  -- Clause 4: member range validity
  have hT3' : wTrue < ctx.ℓ + 1 + c3'.len := lt_of_lt_of_le hT2' (by have := (e3.trans e3').le_len; omega)
  have evT3' : ∀ x, c3'.eval x wTrue = true := fun x => ((e3.trans e3').eval_mono x wTrue hT2').trans (evT2' x)
  obtain ⟨c4, cl4W, e4, l4, hcl4⟩ :=
    mk_fin_array (Δ := 14 * ctx.w + 20) c3'
      (P := fun c k w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w =
        decide ((ctx.pktVal x k 0 = 1 → ctx.pktVal x k 3 < ctx.H) ∧
                (ctx.pktVal x k 0 = 3 → ctx.pktVal x k 3 < ctx.numAuxTypes)))
      (fun _ _ he ⟨hw, ev⟩ => ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x _ hw).trans (ev x)⟩)
      (fun k ca hea => by
        have hTa : wTrue < ctx.ℓ + 1 + ca.len := lt_of_lt_of_le hT3' (by have := hea.le_len; omega)
        have evTa : ∀ x, ca.eval x wTrue = true := fun x => (hea.eval_mono x wTrue hT3').trans (evT3' x)
        obtain ⟨c_a, w1, ea, la, hw1, ev1⟩ := mk_eqConst ca (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
        obtain ⟨c_b, w3, eb1, lb1, hw3, ev3⟩ := mk_eqConst c_a (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 3 (by omega)
        have hTb : wTrue < ctx.ℓ + 1 + c_b.len := lt_of_lt_of_le hTa (by have := (ea.trans eb1).le_len; omega)
        have evTb : ∀ x, c_b.eval x wTrue = true := fun x => ((ea.trans eb1).eval_mono x wTrue hTa).trans (evTa x)
        obtain ⟨c_c, wH, ec1, lc1, hwH, evH⟩ :=
          mk_ltVec c_b (ctx.pktWireVec k 3) (ctx.constVecW wTrue ctx.w ctx.H) (ctx.pktWireVec_lt _ _ _) (ctx.constVecW_lt hTb _ _)
        have hTc : wTrue < ctx.ℓ + 1 + c_c.len := lt_of_lt_of_le hTb (by have := ec1.le_len; omega)
        have evTc : ∀ x, c_c.eval x wTrue = true := fun x => (ec1.eval_mono x wTrue hTb).trans (evTb x)
        obtain ⟨c_d, wA, ed1, ld1, hwA, evA⟩ :=
          mk_ltVec c_c (ctx.pktWireVec k 3) (ctx.constVecW wTrue ctx.w ctx.numAuxTypes) (ctx.pktWireVec_lt _ _ _) (ctx.constVecW_lt hTc _ _)
        have hw1_d : w1 < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hw1 (by have := ((eb1.trans ec1).trans ed1).le_len; omega)
        have hwH_d : wH < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hwH (by have := ed1.le_len; omega)
        obtain ⟨c_e, wI1, ee1, le1, hwI1, evI1⟩ := mk_bin c_d (fun u v => (!u) || v) w1 wH hw1_d hwH_d
        have hw3_e : w3 < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hw3 (by have := ((ec1.trans ed1).trans ee1).le_len; omega)
        have hwA_e : wA < ctx.ℓ + 1 + c_e.len := lt_of_lt_of_le hwA (by have := ee1.le_len; omega)
        obtain ⟨c_f, wI3, ef1, lf1, hwI3, evI3⟩ := mk_bin c_e (fun u v => (!u) || v) w3 wA hw3_e hwA_e
        have hwI1_f : wI1 < ctx.ℓ + 1 + c_f.len := lt_of_lt_of_le hwI1 (by have := ef1.le_len; omega)
        obtain ⟨c_z, wOut, ez1, lz1, hwOut, evOut⟩ := mk_bin c_f (· && ·) wI1 wI3 hwI1_f hwI3
        let e_all := (((((ea.trans eb1).trans ec1).trans ed1).trans ee1).trans ef1).trans ez1
        refine ⟨c_z, wOut, e_all, by omega, hwOut, fun x => ?_⟩
        rw [evOut, ef1.eval_mono x wI1 hwI1, evI1,
            ((eb1.trans ec1).trans ed1).eval_mono x w1 hw1, ev1,
            ed1.eval_mono x wH hwH, evH,
            evI3, ((ec1.trans ed1).trans ee1).eval_mono x w3 hw3, ev3,
            ee1.eval_mono x wA hwA, evA,
            ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec,
            ctx.bitsToNat_constVecW evTb x ctx.w ctx.H ctx.hHw,
            ctx.bitsToNat_constVecW evTc x ctx.w ctx.numAuxTypes ctx.hAuxNw]
        by_cases h1 : ctx.pktVal x k 0 = 1 <;>
        by_cases h3 : ctx.pktVal x k 0 = 3 <;>
        by_cases hH : ctx.pktVal x k 3 < ctx.H <;>
        by_cases hA : ctx.pktVal x k 3 < ctx.numAuxTypes <;>
        simp [h1, h3, hH, hA])
  obtain ⟨c4', wCl4, e4', l4', hwCl4, evCl4⟩ := mk_andFold c4 cl4W (fun k => (hcl4 k).1)
  -- Combine all 4 clauses
  let e14 := (((e2.trans e2').trans e3).trans e3').trans (e4.trans e4')
  let e24 := (e3.trans e3').trans (e4.trans e4')
  let e34 := e4.trans e4'
  have hwCl1' : wCl1 < ctx.ℓ + 1 + c4'.len := lt_of_lt_of_le hwCl1 (by have := e14.le_len; omega)
  have hwCl2' : wCl2 < ctx.ℓ + 1 + c4'.len := lt_of_lt_of_le hwCl2 (by have := e24.le_len; omega)
  obtain ⟨c5, w12, e5, l5, hw12, ev12⟩ := mk_bin c4' (· && ·) wCl1 wCl2 hwCl1' hwCl2'
  have hwCl3' : wCl3 < ctx.ℓ + 1 + c5.len := lt_of_lt_of_le hwCl3 (by have := (e34.trans e5).le_len; omega)
  obtain ⟨c6, w123, e6, l6, hw123, ev123⟩ := mk_bin c5 (· && ·) w12 wCl3 hw12 hwCl3'
  have hwCl4' : wCl4 < ctx.ℓ + 1 + c6.len := lt_of_lt_of_le hwCl4 (by have := (e5.trans e6).le_len; omega)
  obtain ⟨c7, wValid, e7, l7, hwValid, evValid⟩ := mk_bin c6 (· && ·) w123 wCl4 hw123 hwCl4'
  refine ⟨c7, wValid, (((e1.trans e1').trans e14).trans (e5.trans e6)).trans e7, ?_, hwValid, fun x => ?_⟩
  · have hlin : 14 * ctx.w + 20 ≤ 20 * ctx.K_sz := by omega
    have hN2 : ctx.N_pkt ≤ ctx.N_pkt ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hN
    have h1s : ctx.N_pkt * (14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20)) ≤ 40 * ctx.N_pkt ^ 2 * ctx.K_sz := by
      calc ctx.N_pkt * (14 * ctx.w + 20 + ctx.N_pkt * (14 * ctx.w + 20))
          ≤ ctx.N_pkt * (20 * ctx.K_sz + ctx.N_pkt * (20 * ctx.K_sz)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hlin (Nat.mul_le_mul_left _ hlin))
        _ = 20 * ctx.N_pkt * ctx.K_sz + 20 * ctx.N_pkt ^ 2 * ctx.K_sz := by ring
        _ ≤ 20 * ctx.N_pkt ^ 2 * ctx.K_sz + 20 * ctx.N_pkt ^ 2 * ctx.K_sz :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN2)) _
        _ = 40 * ctx.N_pkt ^ 2 * ctx.K_sz := by ring
    have h4s : ctx.N_pkt * (14 * ctx.w + 20) ≤ 20 * ctx.N_pkt ^ 2 * ctx.K_sz := by
      calc ctx.N_pkt * (14 * ctx.w + 20) ≤ ctx.N_pkt * (20 * ctx.K_sz) := Nat.mul_le_mul_left _ hlin
        _ = 20 * ctx.N_pkt * ctx.K_sz := by ring
        _ ≤ 20 * ctx.N_pkt ^ 2 * ctx.K_sz := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN2)
    have hN1 : 4 * (ctx.N_pkt + 1) + 3 ≤ 11 * ctx.N_pkt ^ 2 * ctx.K_sz := by
      have h1 : 1 ≤ ctx.N_pkt ^ 2 * ctx.K_sz := Nat.mul_pos (Nat.pow_pos hN) hK.2.2.1
      have h2 : ctx.N_pkt ≤ ctx.N_pkt ^ 2 * ctx.K_sz := le_trans hN2 (Nat.le_mul_of_pos_right _ hK.2.2.1)
      have h11 : 11 * ctx.N_pkt ^ 2 * ctx.K_sz = 11 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
      omega
    have h40 : 40 * ctx.N_pkt ^ 2 * ctx.K_sz = 40 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
    have h20 : 20 * ctx.N_pkt ^ 2 * ctx.K_sz = 20 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
    have h11 : 11 * ctx.N_pkt ^ 2 * ctx.K_sz = 11 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
    have h200 : 200 * ctx.N_pkt ^ 2 * ctx.K_sz = 200 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
    omega
  · rw [evValid, ev123, ev12, e14.eval_mono x wCl1 hwCl1, evCl1, e24.eval_mono x wCl2 hwCl2, evCl2,
        (e34.trans e5).eval_mono x wCl3 hwCl3, evCl3, (e5.trans e6).eval_mono x wCl4 hwCl4, evCl4]
    unfold validBit
    have hc1 : decide (∀ k₁ : Fin ctx.N_pkt, c1.eval x (cl1W k₁) = true) =
        decide (∀ k₁ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = ctx.pktVal x k₂ 0 →
          (ctx.pktVal x k₁ 0 = 1 ∨ ctx.pktVal x k₁ 0 = 3) →
          ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)) :=
      decide_eq_decide.mpr
        ⟨fun hall k₁ k₂ => by have h := hall k₁; rw [(hcl1 k₁).2 x] at h; exact of_decide_eq_true h k₂,
         fun hall k₁ => by rw [(hcl1 k₁).2 x]; exact decide_eq_true (hall k₁)⟩
    have hc2 : decide (∀ k₁ : Fin ctx.N_pkt, c2.eval x (cl2W k₁) = true) =
        decide (∀ k₁ k₂ : Fin ctx.N_pkt, k₁ ≠ k₂ → ctx.pktVal x k₁ 0 = 6 → ctx.pktVal x k₂ 0 = 6 →
          ¬ (ctx.pktVal x k₁ 1 = ctx.pktVal x k₂ 1 ∧ ctx.pktVal x k₁ 2 = ctx.pktVal x k₂ 2)) :=
      decide_eq_decide.mpr
        ⟨fun hall k₁ k₂ => by have h := hall k₁; rw [(hcl2 k₁).2 x] at h; exact of_decide_eq_true h k₂,
         fun hall k₁ => by rw [(hcl2 k₁).2 x]; exact decide_eq_true (hall k₁)⟩
    have hc3 : decide (∀ k₀ : Fin ctx.N_pkt, c3.eval x (cl3W k₀) = true) =
        decide (∀ k₀ : Fin ctx.N_pkt, ctx.pktVal x k₀ 0 = 6 →
          ctx.pktVal x k₀ 3 ≤ ctx.M_W ∧
          (Finset.univ.filter fun k_att : Fin ctx.N_pkt =>
            ctx.pktVal x k_att 0 = 4 ∧ ctx.pktVal x k_att 1 = ctx.pktVal x k₀ 1 ∧
            ctx.pktVal x k_att 7 = ctx.pktVal x k₀ 2).card ≤ 2) :=
      decide_eq_decide.mpr ⟨fun hall k₀ => of_decide_eq_true ((hcl3 k₀).2 x ▸ hall k₀),
        fun hall k₀ => by rw [(hcl3 k₀).2 x]; exact decide_eq_true (hall k₀)⟩
    have hc4 : decide (∀ k : Fin ctx.N_pkt, c4.eval x (cl4W k) = true) =
        decide (∀ k : Fin ctx.N_pkt,
          (ctx.pktVal x k 0 = 1 → ctx.pktVal x k 3 < ctx.H) ∧
          (ctx.pktVal x k 0 = 3 → ctx.pktVal x k 3 < ctx.numAuxTypes)) :=
      decide_eq_decide.mpr ⟨fun hall k => of_decide_eq_true ((hcl4 k).2 x ▸ hall k),
        fun hall k => by rw [(hcl4 k).2 x]; exact decide_eq_true (hall k)⟩
    rw [hc1, hc2, hc3, hc4]

/-- Step 4.2: Build `bundleOwner` wires `(ownFound, ownBase [eBits], ownW [w])` for all `k_att`. -/
private lemma build_bundleOwners (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true) :
    ∃ (c' : BCirc ctx.ℓ)
      (ownFound : Fin ctx.N_pkt → ℕ)
      (ownBase : Fin ctx.N_pkt → Fin ctx.eBits → ℕ)
      (ownW : Fin ctx.N_pkt → Fin ctx.w → ℕ),
      c0.Ext c' ∧ c'.len ≤ c0.len + ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20) ∧
      (∀ k_att, ownFound k_att < ctx.ℓ + 1 + c'.len) ∧
      (∀ k_att b, ownBase k_att b < ctx.ℓ + 1 + c'.len) ∧
      (∀ k_att b, ownW k_att b < ctx.ℓ + 1 + c'.len) ∧
      ∀ x (k_att : Fin ctx.N_pkt),
        c'.eval x (ownFound k_att) = (ctx.bundleOwner x k_att).1 ∧
        bitsToNat (fun b : Fin ctx.eBits => c'.eval x (ownBase k_att b)) =
          ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x k_att).2.1.1 * ctx.M_W ∧
        bitsToNat (fun b : Fin ctx.w => c'.eval x (ownW k_att b)) = (ctx.bundleOwner x k_att).2.2 := by
  have h6 := ctx.six_lt_two_pow_w
  let α := ℕ × (Fin ctx.eBits → ℕ) × (Fin ctx.w → ℕ)
  obtain ⟨c', arr, e, l, harr⟩ :=
    mk_fin_array (Δ := ctx.N_pkt * (10 * ctx.w + 3 * ctx.eBits + 20)) (α := α) c0
      (P := fun c k_att res =>
        res.1 < ctx.ℓ + 1 + c.len ∧
        (∀ b, res.2.1 b < ctx.ℓ + 1 + c.len) ∧
        (∀ b, res.2.2 b < ctx.ℓ + 1 + c.len) ∧
        ∀ x,
          c.eval x res.1 = (ctx.bundleOwner x k_att).1 ∧
          bitsToNat (fun b : Fin ctx.eBits => c.eval x (res.2.1 b)) =
            ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x k_att).2.1.1 * ctx.M_W ∧
          bitsToNat (fun b : Fin ctx.w => c.eval x (res.2.2 b)) = (ctx.bundleOwner x k_att).2.2)
      (fun k_att res he ⟨h1, h2, h3, ev⟩ =>
        ⟨lt_of_lt_of_le h1 (by have := he.le_len; omega),
         fun b => lt_of_lt_of_le (h2 b) (by have := he.le_len; omega),
         fun b => lt_of_lt_of_le (h3 b) (by have := he.le_len; omega),
         fun x => by
           have hev := ev x
           refine ⟨(he.eval_mono x _ h1).trans hev.1, ?_, ?_⟩
           · calc bitsToNat (fun b => _ ) = bitsToNat (fun b => _ ) := by congr 1; funext b; exact he.eval_mono x _ (h2 b)
               _ = _ := hev.2.1
           · calc bitsToNat (fun b => _ ) = bitsToNat (fun b => _ ) := by congr 1; funext b; exact he.eval_mono x _ (h3 b)
               _ = _ := hev.2.2⟩)
      (fun k_att ca hea => by
        have hTa : wTrue < ctx.ℓ + 1 + ca.len := lt_of_lt_of_le hT (by have := hea.le_len; omega)
        have evTa : ∀ x, ca.eval x wTrue = true := fun x => (hea.eval_mono x wTrue hT).trans (evT x)
        have hloop : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
            ∃ (cm : BCirc ctx.ℓ) (res : α),
              ca.Ext cm ∧ cm.len ≤ ca.len + m * (10 * ctx.w + 3 * ctx.eBits + 20) ∧
              res.1 < ctx.ℓ + 1 + cm.len ∧ (∀ b, res.2.1 b < ctx.ℓ + 1 + cm.len) ∧
              (∀ b, res.2.2 b < ctx.ℓ + 1 + cm.len) ∧
              ∀ x,
                let st := Fin.foldl m
                  (fun acc (i : Fin m) =>
                    let k₀ : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    if ctx.pktVal x k₀ 0 = 6 ∧ ctx.pktVal x k₀ 1 = ctx.pktVal x k_att 1 ∧
                       ctx.pktVal x k₀ 2 = ctx.pktVal x k_att 7
                    then (true, k₀, ctx.pktVal x k₀ 3)
                    else acc)
                  (false, ⟨0, ctx.N_pkt_pos⟩, 0)
                cm.eval x res.1 = st.1 ∧
                bitsToNat (fun b : Fin ctx.eBits => cm.eval x (res.2.1 b)) =
                  ctx.N_pkt * (ctx.M_E + ctx.M_ext) + st.2.1.1 * ctx.M_W ∧
                bitsToNat (fun b : Fin ctx.w => cm.eval x (res.2.2 b)) = st.2.2 := by
          intro m
          induction m with
          | zero =>
            intro _
            have hbase0_lt : ctx.N_pkt * (ctx.M_E + ctx.M_ext) + 0 * ctx.M_W < 2 ^ ctx.eBits := by
              have h1 : ctx.N_pkt * (ctx.M_E + ctx.M_ext) + 0 * ctx.M_W < ctx.E_tot :=
                ctx.eBundle_lt ⟨0, ctx.N_pkt_pos⟩ ⟨0, ctx.hMW1⟩
              exact lt_trans h1 ctx.E_tot_lt_pow_eBits
            refine ⟨ca, (ctx.ℓ, ctx.constVecW wTrue ctx.eBits (ctx.N_pkt * (ctx.M_E + ctx.M_ext)), fun _ => ctx.ℓ),
              BCirc.Ext.refl ca, by simp, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
              ctx.constVecW_lt hTa _ _, fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _), fun x => ?_⟩
            simp only [Fin.foldl_zero, zero_mul, add_zero, ctx.eval_false ca x,
              ctx.bitsToNat_constVecW evTa x ctx.eBits (ctx.N_pkt * (ctx.M_E + ctx.M_ext)) (by simpa using hbase0_lt)]
            exact ⟨trivial, trivial, by simp [bitsToNat]⟩
          | succ m ih =>
            intro hm
            obtain ⟨c1, ⟨f1, b1, w1⟩, e1, l1, hf1, hb1, hw1, ev1⟩ := ih (by omega)
            let k₀ : Fin ctx.N_pkt := ⟨m, hm⟩
            have hT1 : wTrue < ctx.ℓ + 1 + c1.len := lt_of_lt_of_le hTa (by have := e1.le_len; omega)
            have evT1 : ∀ x, c1.eval x wTrue = true := fun x => (e1.eval_mono x wTrue hTa).trans (evTa x)
            obtain ⟨c2, w6, e2, l2, hw6, ev6⟩ := mk_eqConst c1 (ctx.pktWireVec k₀ 0) (ctx.pktWireVec_lt _ _ _) 6 h6
            obtain ⟨c3, wC1, e3, l3, hwC1, evC1⟩ := mk_eqVec c2 (ctx.pktWireVec k₀ 1) (ctx.pktWireVec k_att 1) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
            obtain ⟨c4, wC2, e4, l4, hwC2, evC2⟩ := mk_eqVec c3 (ctx.pktWireVec k₀ 2) (ctx.pktWireVec k_att 7) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
            have hw6_4 : w6 < ctx.ℓ + 1 + c4.len := lt_of_lt_of_le hw6 (by have := (e3.trans e4).le_len; omega)
            have hwC1_4 : wC1 < ctx.ℓ + 1 + c4.len := lt_of_lt_of_le hwC1 (by have := e4.le_len; omega)
            obtain ⟨c5, w61, e5, l5, hw61, ev61⟩ := mk_bin c4 (· && ·) w6 wC1 hw6_4 hwC1_4
            have hwC2_5 : wC2 < ctx.ℓ + 1 + c5.len := lt_of_lt_of_le hwC2 (by have := e5.le_len; omega)
            obtain ⟨c6, wCond, e6, l6, hwCond, evCond⟩ := mk_bin c5 (· && ·) w61 wC2 hw61 hwC2_5
            let e16 := (((e2.trans e3).trans e4).trans e5).trans e6
            have hf1_6 : f1 < ctx.ℓ + 1 + c6.len := lt_of_lt_of_le hf1 (by have := e16.le_len; omega)
            obtain ⟨c7, f2, e7, l7, hf2, evf2⟩ := mk_bin c6 (· || ·) wCond f1 hwCond hf1_6
            have hCond7 : wCond < ctx.ℓ + 1 + c7.len := lt_of_lt_of_le hwCond (by have := e7.le_len; omega)
            have hT7 : wTrue < ctx.ℓ + 1 + c7.len := lt_of_lt_of_le hT1 (by have := (e16.trans e7).le_len; omega)
            have evT7 : ∀ x, c7.eval x wTrue = true := fun x => ((e16.trans e7).eval_mono x wTrue hT1).trans (evT1 x)
            have hb1_7 : ∀ b, b1 b < ctx.ℓ + 1 + c7.len := fun b => lt_of_lt_of_le (hb1 b) (by have := (e16.trans e7).le_len; omega)
            let baseK : ℕ := ctx.N_pkt * (ctx.M_E + ctx.M_ext) + k₀.1 * ctx.M_W
            have hbaseK_lt : baseK < 2 ^ ctx.eBits := by
              have hlt : baseK < ctx.E_tot := by
                have := ctx.eBundle_lt k₀ ⟨0, ctx.hMW1⟩; dsimp [baseK]; omega
              exact lt_trans hlt ctx.E_tot_lt_pow_eBits
            obtain ⟨c8, b2, e8, l8, hb2, evb2⟩ := mk_muxVec c7 wCond (ctx.constVecW wTrue ctx.eBits baseK) b1 hCond7 (ctx.constVecW_lt hT7 _ _) hb1_7
            have hCond8 : wCond < ctx.ℓ + 1 + c8.len := lt_of_lt_of_le hCond7 (by have := e8.le_len; omega)
            have hw1_8 : ∀ b, w1 b < ctx.ℓ + 1 + c8.len := fun b => lt_of_lt_of_le (hw1 b) (by have := ((e16.trans e7).trans e8).le_len; omega)
            obtain ⟨c9, w2', e9, l9, hw2', evw2⟩ := mk_muxVec c8 wCond (ctx.pktWireVec k₀ 3) w1 hCond8 (ctx.pktWireVec_lt _ _ _) hw1_8
            let e_step := ((e16.trans e7).trans e8).trans e9
            refine ⟨c9, (f2, b2, w2'), e1.trans e_step, ?_,
              lt_of_lt_of_le hf2 (by have := (e8.trans e9).le_len; omega),
              fun b => lt_of_lt_of_le (hb2 b) (by have := e9.le_len; omega),
              hw2', fun x => ?_⟩
            · have : (m + 1) * (10 * ctx.w + 3 * ctx.eBits + 20) = m * (10 * ctx.w + 3 * ctx.eBits + 20) + (10 * ctx.w + 3 * ctx.eBits + 20) := by ring
              omega
            · dsimp only
              rw [Fin.foldl_succ_last]; simp only [Fin.val_last, Fin.val_castSucc]
              have hc_val : c6.eval x wCond =
                  decide (ctx.pktVal x k₀ 0 = 6 ∧ ctx.pktVal x k₀ 1 = ctx.pktVal x k_att 1 ∧
                          ctx.pktVal x k₀ 2 = ctx.pktVal x k_att 7) := by
                rw [evCond, ev61, (e3.trans e4).eval_mono x w6 hw6, ev6, e4.eval_mono x wC1 hwC1, evC1,
                    e5.eval_mono x wC2 hwC2, evC2]
                simp only [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec]
                by_cases hA : ctx.pktVal x k₀ 0 = 6 <;>
                by_cases hB : ctx.pktVal x k₀ 1 = ctx.pktVal x k_att 1 <;>
                by_cases hC : ctx.pktVal x k₀ 2 = ctx.pktVal x k_att 7 <;>
                simp [hA, hB, hC]
              obtain ⟨hef, heb, hew⟩ := ev1 x
              have hcf : c9.eval x f2 = (c6.eval x wCond || c1.eval x f1) := by
                rw [(e8.trans e9).eval_mono x f2 hf2, evf2, e16.eval_mono x f1 hf1]
              have hcb : (fun b : Fin ctx.eBits => c9.eval x (b2 b)) =
                  fun b => if c6.eval x wCond then Nat.testBit baseK b.1 else c1.eval x (b1 b) := by
                funext b
                rw [e9.eval_mono x (b2 b) (hb2 b), evb2, e7.eval_mono x wCond hwCond,
                    ctx.eval_constVecW evT7 x ctx.eBits baseK b, (e16.trans e7).eval_mono x (b1 b) (hb1 b)]
              have hcw : (fun b : Fin ctx.w => c9.eval x (w2' b)) =
                  fun b => if c6.eval x wCond then ctx.pktBit x k₀ 3 b else c1.eval x (w1 b) := by
                funext b
                rw [evw2, (e7.trans e8).eval_mono x wCond hwCond,
                    show c8.eval x (ctx.pktWireVec k₀ 3 b) = ctx.pktBit x k₀ 3 b from ctx.eval_input c8 x (ctx.pktWire k₀ 3 b),
                    ((e16.trans e7).trans e8).eval_mono x (w1 b) (hw1 b)]
              rw [hcf, hcb, hcw, hc_val]
              dsimp only [k₀] at hbaseK_lt ⊢
              by_cases hcond : ctx.pktVal x ⟨m, hm⟩ 0 = 6 ∧ ctx.pktVal x ⟨m, hm⟩ 1 = ctx.pktVal x k_att 1 ∧
                  ctx.pktVal x ⟨m, hm⟩ 2 = ctx.pktVal x k_att 7
              · simp only [hcond]
                exact ⟨rfl, bitsToNat_testBit ctx.eBits baseK hbaseK_lt, rfl⟩
              · simp only [hcond, ite_false]
                exact ⟨hef, heb, hew⟩
        exact hloop ctx.N_pkt le_rfl)
  refine ⟨c', fun k => (arr k).1, fun k => (arr k).2.1, fun k => (arr k).2.2, e, ?_,
    fun k => (harr k).1, fun k => (harr k).2.1, fun k => (harr k).2.2.1, fun x k => (harr k).2.2.2 x⟩
  have : ctx.N_pkt * (ctx.N_pkt * (10 * ctx.w + 3 * ctx.eBits + 20)) = ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20) := by ring
  omega

/-- Step 4.3: Build `portDesc x k p'` wires `(pd0 [w], pd1 [w2], pd2 [w])` for one `(k, p')`. -/
private lemma build_portDesc (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true)
    (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    ∃ (c' : BCirc ctx.ℓ)
      (pd0 : Fin ctx.w → ℕ) (pd1 : Fin ctx.w2 → ℕ) (pd2 : Fin ctx.w → ℕ),
      c0.Ext c' ∧ c'.len ≤ c0.len + (ctx.H + 1) * (15 * ctx.w + 25) ∧
      (∀ b, pd0 b < ctx.ℓ + 1 + c'.len) ∧
      (∀ b, pd1 b < ctx.ℓ + 1 + c'.len) ∧
      (∀ b, pd2 b < ctx.ℓ + 1 + c'.len) ∧
      ∀ x,
        bitsToNat (fun b : Fin ctx.w => c'.eval x (pd0 b)) = (ctx.portDesc x k p').1 ∧
        bitsToNat (fun b : Fin ctx.w2 => c'.eval x (pd1 b)) = (ctx.portDesc x k p').2.1 ∧
        bitsToNat (fun b : Fin ctx.w => c'.eval x (pd2 b)) = (ctx.portDesc x k p').2.2 := by
  have h6 := ctx.six_lt_two_pow_w
  -- Base: if tag k = 3 then (0, p'.1, 0) else (0, 0, 0)
  obtain ⟨c1, wTag1, e1, l1, hwTag1, evTag1⟩ := mk_eqConst c0 (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
  obtain ⟨c2, wTag3, e2, l2, hwTag3, evTag3⟩ := mk_eqConst c1 (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 3 (by omega)
  have hT2 : wTrue < ctx.ℓ + 1 + c2.len := lt_of_lt_of_le hT (by have := (e1.trans e2).le_len; omega)
  have evT2 : ∀ x, c2.eval x wTrue = true := fun x => ((e1.trans e2).eval_mono x wTrue hT).trans (evT x)
  obtain ⟨c3, b1_0, e3, l3, hb1_0, evb1_0⟩ :=
    mk_muxVec c2 wTag3 (ctx.constVecW wTrue ctx.w2 p'.1) (fun _ => ctx.ℓ) hwTag3 (ctx.constVecW_lt hT2 _ _) (fun _ => by omega)
  -- Loop over v : Fin ctx.H, muxing when tag k = 1 ∧ f3 k = v
  let α := (Fin ctx.w → ℕ) × (Fin ctx.w2 → ℕ) × (Fin ctx.w → ℕ)
  have hloop : ∀ (m : ℕ) (hm : m ≤ ctx.H),
      ∃ (cm : BCirc ctx.ℓ) (pd : α),
        c3.Ext cm ∧ cm.len ≤ c3.len + m * (15 * ctx.w + 25) ∧
        (∀ b, pd.1 b < ctx.ℓ + 1 + cm.len) ∧
        (∀ b, pd.2.1 b < ctx.ℓ + 1 + cm.len) ∧
        (∀ b, pd.2.2 b < ctx.ℓ + 1 + cm.len) ∧
        ∀ x,
          let expected : ℕ × ℕ × ℕ :=
            if ctx.pktVal x k 0 = 1 then
              if hv : ctx.pktVal x k 3 < m then
                let v : Fin ctx.H := ⟨ctx.pktVal x k 3, lt_of_lt_of_le hv hm⟩
                if hp : p'.1 < ctx.localDeg v then
                  let info := ctx.localPort v ⟨p'.1, hp⟩
                  (info.1.1, info.2.1.1, if info.2.2 then 1 else 0)
                else (0, 0, 0)
              else (0, 0, 0)
            else if ctx.pktVal x k 0 = 3 then (0, p'.1, 0) else (0, 0, 0)
          bitsToNat (fun b : Fin ctx.w => cm.eval x (pd.1 b)) = expected.1 ∧
          bitsToNat (fun b : Fin ctx.w2 => cm.eval x (pd.2.1 b)) = expected.2.1 ∧
          bitsToNat (fun b : Fin ctx.w => cm.eval x (pd.2.2 b)) = expected.2.2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨c3, (fun _ => ctx.ℓ, b1_0, fun _ => ctx.ℓ), BCirc.Ext.refl c3, by simp,
        fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _), hb1_0,
        fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _), fun x => ?_⟩
      dsimp only
      have h0w : bitsToNat (fun _ : Fin ctx.w => c3.eval x ctx.ℓ) = 0 := by simp [ctx.eval_false, bitsToNat]
      have hb1_val : (fun b : Fin ctx.w2 => c3.eval x (b1_0 b)) =
          fun b => if decide (ctx.pktVal x k 0 = 3) then Nat.testBit p'.1 b.1 else false := by
        funext b
        rw [evb1_0, evTag3, ctx.bitsToNat_pktWireVec, ctx.eval_constVecW evT2 x ctx.w2 p'.1 b, ctx.eval_false c2 x]
      rw [h0w, hb1_val]
      by_cases ht1 : ctx.pktVal x k 0 = 1
      · have hnt3 : ¬ (ctx.pktVal x k 0 = 3) := by omega
        simp only [ht1, ite_true, Nat.not_lt_zero, dite_false]
        exact ⟨trivial, by simp [bitsToNat], trivial⟩
      · simp only [ht1, ite_false]
        by_cases ht3 : ctx.pktVal x k 0 = 3
        · simp only [ht3, ite_true, decide_true]
          exact ⟨trivial, bitsToNat_testBit ctx.w2 p'.1 (lt_trans p'.2 ctx.M_ext_lt_pow_w2), trivial⟩
        · simp only [ht3, ite_false, decide_false, Bool.false_eq_true]
          exact ⟨trivial, by simp [bitsToNat], trivial⟩
    | succ m ih =>
      intro hm
      obtain ⟨ca, ⟨p0, p1, p2⟩, ea, la, hp0, hp1, hp2, eva⟩ := ih (by omega)
      let v : Fin ctx.H := ⟨m, hm⟩
      have hv_lt : m < 2 ^ ctx.w := lt_trans hm ctx.hHw
      obtain ⟨cb, wEqV, eb, lb, hwEqV, evEqV⟩ := mk_eqConst ca (ctx.pktWireVec k 3) (ctx.pktWireVec_lt _ _ _) m hv_lt
      have hwTag1_b : wTag1 < ctx.ℓ + 1 + cb.len :=
        lt_of_lt_of_le hwTag1 (by have := (((e2.trans e3).trans ea).trans eb).le_len; omega)
      obtain ⟨cc, wCond, ec, lc, hwCond, evCond⟩ := mk_bin cb (· && ·) wTag1 wEqV hwTag1_b hwEqV
      have hTc : wTrue < ctx.ℓ + 1 + cc.len :=
        lt_of_lt_of_le hT2 (by have := ((e3.trans ea).trans (eb.trans ec)).le_len; omega)
      have evTc : ∀ x, cc.eval x wTrue = true := fun x =>
        (((e3.trans ea).trans (eb.trans ec)).eval_mono x wTrue hT2).trans (evT2 x)
      let val0 : ℕ := if hp : p'.1 < ctx.localDeg v then (ctx.localPort v ⟨p'.1, hp⟩).1.1 else 0
      let val1 : ℕ := if hp : p'.1 < ctx.localDeg v then (ctx.localPort v ⟨p'.1, hp⟩).2.1.1 else 0
      let val2 : ℕ := if hp : p'.1 < ctx.localDeg v then (if (ctx.localPort v ⟨p'.1, hp⟩).2.2 then 1 else 0) else 0
      have hval0_lt : val0 < 2 ^ ctx.w := by
        dsimp [val0]; split_ifs with hp; exact lt_trans (ctx.localPort v ⟨p'.1, hp⟩).1.2 ctx.hEw; omega
      have hval1_lt : val1 < 2 ^ ctx.w2 := by
        dsimp [val1]; split_ifs with hp
        · have h1 : (ctx.localPort v ⟨p'.1, hp⟩).2.1.1 < 2 ^ ctx.w :=
            lt_trans (ctx.localPort v ⟨p'.1, hp⟩).2.1.2 ctx.huw
          have h2 : 2 ^ ctx.w ≤ 2 ^ ctx.w2 := Nat.pow_le_pow_right (by norm_num) (by unfold w2; omega)
          omega
        · exact Nat.two_pow_pos _
      have hval2_lt : val2 < 2 ^ ctx.w := by dsimp [val2]; split_ifs <;> omega
      have hp0_c : ∀ b, p0 b < ctx.ℓ + 1 + cc.len := fun b => lt_of_lt_of_le (hp0 b) (by have := (eb.trans ec).le_len; omega)
      obtain ⟨cd, q0, ed, ld, hq0, evq0⟩ := mk_muxVec cc wCond (ctx.constVecW wTrue ctx.w val0) p0 hwCond (ctx.constVecW_lt hTc _ _) hp0_c
      have hwCond_d : wCond < ctx.ℓ + 1 + cd.len := lt_of_lt_of_le hwCond (by have := ed.le_len; omega)
      have hTd : wTrue < ctx.ℓ + 1 + cd.len := lt_of_lt_of_le hTc (by have := ed.le_len; omega)
      have evTd : ∀ x, cd.eval x wTrue = true := fun x => (ed.eval_mono x wTrue hTc).trans (evTc x)
      have hp1_d : ∀ b, p1 b < ctx.ℓ + 1 + cd.len := fun b => lt_of_lt_of_le (hp1 b) (by have := ((eb.trans ec).trans ed).le_len; omega)
      obtain ⟨ce, q1, ee, le, hq1, evq1⟩ := mk_muxVec cd wCond (ctx.constVecW wTrue ctx.w2 val1) p1 hwCond_d (ctx.constVecW_lt hTd _ _) hp1_d
      have hwCond_e : wCond < ctx.ℓ + 1 + ce.len := lt_of_lt_of_le hwCond_d (by have := ee.le_len; omega)
      have hTe : wTrue < ctx.ℓ + 1 + ce.len := lt_of_lt_of_le hTd (by have := ee.le_len; omega)
      have evTe : ∀ x, ce.eval x wTrue = true := fun x => (ee.eval_mono x wTrue hTd).trans (evTd x)
      have hp2_e : ∀ b, p2 b < ctx.ℓ + 1 + ce.len := fun b => lt_of_lt_of_le (hp2 b) (by have := (((eb.trans ec).trans ed).trans ee).le_len; omega)
      obtain ⟨cf, q2, ef, lf, hq2, evq2⟩ := mk_muxVec ce wCond (ctx.constVecW wTrue ctx.w val2) p2 hwCond_e (ctx.constVecW_lt hTe _ _) hp2_e
      let e_step := (((eb.trans ec).trans ed).trans ee).trans ef
      refine ⟨cf, (q0, q1, q2), ea.trans e_step, ?_,
        fun b => lt_of_lt_of_le (hq0 b) (by have := (ee.trans ef).le_len; omega),
        fun b => lt_of_lt_of_le (hq1 b) (by have := ef.le_len; omega),
        hq2, fun x => ?_⟩
      · have : (m + 1) * (15 * ctx.w + 25) = m * (15 * ctx.w + 25) + (15 * ctx.w + 25) := by ring
        unfold w2 at le; omega
      · dsimp only
        have hc_val : cc.eval x wCond = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = m) := by
          rw [evCond, (((e2.trans e3).trans ea).trans eb).eval_mono x wTag1 hwTag1, evTag1,
              evEqV, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
          by_cases hA : ctx.pktVal x k 0 = 1 <;> by_cases hB : ctx.pktVal x k 3 = m <;> simp [hA, hB]
        obtain ⟨he0, he1, he2⟩ := eva x
        have hq0_f : (fun b : Fin ctx.w => cf.eval x (q0 b)) =
            fun b => if cc.eval x wCond then Nat.testBit val0 b.1 else ca.eval x (p0 b) := by
          funext b; rw [(ee.trans ef).eval_mono x (q0 b) (hq0 b), evq0, ctx.eval_constVecW evTc x ctx.w val0 b,
            (eb.trans ec).eval_mono x (p0 b) (hp0 b)]
        have hq1_f : (fun b : Fin ctx.w2 => cf.eval x (q1 b)) =
            fun b => if cc.eval x wCond then Nat.testBit val1 b.1 else ca.eval x (p1 b) := by
          funext b; rw [ef.eval_mono x (q1 b) (hq1 b), evq1, ed.eval_mono x wCond hwCond,
            ctx.eval_constVecW evTd x ctx.w2 val1 b, ((eb.trans ec).trans ed).eval_mono x (p1 b) (hp1 b)]
        have hq2_f : (fun b : Fin ctx.w => cf.eval x (q2 b)) =
            fun b => if cc.eval x wCond then Nat.testBit val2 b.1 else ca.eval x (p2 b) := by
          funext b; rw [evq2, (ed.trans ee).eval_mono x wCond hwCond,
            ctx.eval_constVecW evTe x ctx.w val2 b, (((eb.trans ec).trans ed).trans ee).eval_mono x (p2 b) (hp2 b)]
        rw [hq0_f, hq1_f, hq2_f, hc_val]
        by_cases ht1 : ctx.pktVal x k 0 = 1
        · by_cases hvm : ctx.pktVal x k 3 = m
          · have hlt : ctx.pktVal x k 3 < m + 1 := by omega
            have hcondT : decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = m) = true := decide_eq_true ⟨ht1, hvm⟩
            rw [hcondT]
            simp only [ite_true, ht1, dif_pos hlt]
            rw [bitsToNat_testBit ctx.w val0 hval0_lt, bitsToNat_testBit ctx.w2 val1 hval1_lt, bitsToNat_testBit ctx.w val2 hval2_lt]
            dsimp only [val0, val1, val2]
            have hv_sub : (⟨ctx.pktVal x k 3, lt_of_lt_of_le hlt hm⟩ : Fin ctx.H) = v := Fin.ext hvm
            generalize (⟨ctx.pktVal x k 3, lt_of_lt_of_le hlt hm⟩ : Fin ctx.H) = v' at hv_sub ⊢
            subst hv_sub
            split_ifs <;> exact ⟨rfl, rfl, rfl⟩
          · have hnd : ¬ (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = m) := fun h => hvm h.2
            rw [decide_eq_false hnd]
            simp only [Bool.false_eq_true, ite_false, ht1, ite_true]
            by_cases hlt : ctx.pktVal x k 3 < m
            · have hlt' : ctx.pktVal x k 3 < m + 1 := by omega
              simp only [ht1, ite_true, dif_pos hlt] at he0 he1 he2
              simp only [dif_pos hlt']
              exact ⟨he0, he1, he2⟩
            · have hlt' : ¬ (ctx.pktVal x k 3 < m + 1) := by omega
              simp only [ht1, ite_true, dif_neg hlt] at he0 he1 he2
              simp only [dif_neg hlt']
              exact ⟨he0, he1, he2⟩
        · have hnd : ¬ (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = m) := fun h => ht1 h.1
          rw [decide_eq_false hnd]
          simp only [Bool.false_eq_true, ite_false, ht1, ite_false] at he0 he1 he2 ⊢
          exact ⟨he0, he1, he2⟩
  obtain ⟨c', ⟨p0, p1, p2⟩, e', l', hp0, hp1, hp2, ev'⟩ := hloop ctx.H le_rfl
  refine ⟨c', p0, p1, p2, ((e1.trans e2).trans e3).trans e', ?_, hp0, hp1, hp2, fun x => ?_⟩
  · have : (ctx.H + 1) * (15 * ctx.w + 25) = ctx.H * (15 * ctx.w + 25) + (15 * ctx.w + 25) := by ring
    unfold w2 at l3; omega
  · unfold portDesc; exact ev' x

/-- Step 4.4a: Build `portRoute x k p'` wires `(rIsOut, rEdge [eBits], rZeta)` for one `(k, p')`. -/
private lemma build_portRoute_one (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true)
    (ownFound : Fin ctx.N_pkt → ℕ)
    (ownBase : Fin ctx.N_pkt → Fin ctx.eBits → ℕ)
    (ownW : Fin ctx.N_pkt → Fin ctx.w → ℕ)
    (hOF : ∀ k_att, ownFound k_att < ctx.ℓ + 1 + c0.len)
    (hOB : ∀ k_att b, ownBase k_att b < ctx.ℓ + 1 + c0.len)
    (hOW : ∀ k_att b, ownW k_att b < ctx.ℓ + 1 + c0.len)
    (evOwn : ∀ x k_att,
      c0.eval x (ownFound k_att) = (ctx.bundleOwner x k_att).1 ∧
      bitsToNat (fun b : Fin ctx.eBits => c0.eval x (ownBase k_att b)) =
        ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x k_att).2.1.1 * ctx.M_W ∧
      bitsToNat (fun b : Fin ctx.w => c0.eval x (ownW k_att b)) = (ctx.bundleOwner x k_att).2.2)
    (k : Fin ctx.N_pkt) (p' : Fin ctx.M_ext) :
    ∃ (c' : BCirc ctx.ℓ) (rIsOut : ℕ) (rEdge : Fin ctx.eBits → ℕ) (rZeta : ℕ),
      c0.Ext c' ∧
      c'.len ≤ c0.len + (ctx.H + 1) * (15 * ctx.w + 25) +
        ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120) ∧
      rIsOut < ctx.ℓ + 1 + c'.len ∧ (∀ b, rEdge b < ctx.ℓ + 1 + c'.len) ∧ rZeta < ctx.ℓ + 1 + c'.len ∧
      ∀ x,
        c'.eval x rIsOut = (ctx.portRoute x k p').2.1 ∧
        c'.eval x rZeta = (ctx.portRoute x k p').2.2.2.2 ∧
        (ctx.validBit x = true →
          bitsToNat (fun b : Fin ctx.eBits => c'.eval x (rEdge b)) = (ctx.portRoute x k p').2.2.2.1) := by
  have h6 := ctx.six_lt_two_pow_w
  have hw2_lt : ctx.w < 2 ^ ctx.w2 := by
    have h1 := ctx.w_lt_pow_w
    have h2 : 2 ^ ctx.w ≤ 2 ^ ctx.w2 := Nat.pow_le_pow_right (by norm_num) (by unfold w2; omega)
    omega
  obtain ⟨c1, pd0, pd1, pd2, e1, l1, hpd0, hpd1, hpd2, evPD⟩ := ctx.build_portDesc c0 wTrue hT evT k p'
  have hT1 : wTrue < ctx.ℓ + 1 + c1.len := lt_of_lt_of_le hT (by have := e1.le_len; omega)
  have evT1 : ∀ x, c1.eval x wTrue = true := fun x => (e1.eval_mono x wTrue hT).trans (evT x)
  let Δstep : ℕ := 60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120
  have hloop : ∀ (m : ℕ) (hm : m ≤ ctx.N_pkt),
      ∃ (cm : BCirc ctx.ℓ) (rOut : ℕ) (rEdge : Fin ctx.eBits → ℕ) (rZb : ℕ),
        c1.Ext cm ∧ cm.len ≤ c1.len + m * Δstep ∧
        rOut < ctx.ℓ + 1 + cm.len ∧ (∀ b, rEdge b < ctx.ℓ + 1 + cm.len) ∧ rZb < ctx.ℓ + 1 + cm.len ∧
        ∀ x,
          let st := Fin.foldl m
            (fun acc (i : Fin m) =>
              let k_att : Fin ctx.N_pkt := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
              if ctx.matchInt x k p' k_att then
                let own := ctx.bundleOwner x k_att
                let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
                (true, false, k_att, ctx.N_pkt * (ctx.M_E + ctx.M_ext) + own.2.1.1 * ctx.M_W + off, false)
              else if ctx.matchOut x k p' k_att then
                let off := (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6
                let zb := if h : off < ctx.w then ctx.pktBit x k_att 8 ⟨off, h⟩ else false
                (false, true, k_att, (ctx.ePin k p').1, zb)
              else acc)
            (false, false, ⟨0, ctx.N_pkt_pos⟩, (ctx.ePin k p').1, false)
          cm.eval x rOut = st.2.1 ∧
          cm.eval x rZb = st.2.2.2.2 ∧
          (ctx.validBit x = true →
            bitsToNat (fun b : Fin ctx.eBits => cm.eval x (rEdge b)) = st.2.2.2.1) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨c1, ctx.ℓ, ctx.constVecW wTrue ctx.eBits (ctx.ePin k p').1, ctx.ℓ,
        BCirc.Ext.refl c1, by simp, by omega, ctx.constVecW_lt hT1 _ _, by omega, fun x => ?_⟩
      simp only [Fin.foldl_zero, ctx.eval_false c1 x]
      exact ⟨trivial, trivial, fun _ => ctx.bitsToNat_constVecW evT1 x ctx.eBits (ctx.ePin k p').1 (lt_trans (ctx.ePin k p').2 ctx.E_tot_lt_pow_eBits)⟩
    | succ m ih =>
      intro hm
      obtain ⟨ca, rOut1, rEdge1, rZb1, ea, la, hrOut1, hrEdge1, hrZb1, eva⟩ := ih (by omega)
      let k_att : Fin ctx.N_pkt := ⟨m, hm⟩
      have hTa : wTrue < ctx.ℓ + 1 + ca.len := lt_of_lt_of_le hT1 (by have := ea.le_len; omega)
      have evTa : ∀ x, ca.eval x wTrue = true := fun x => (ea.eval_mono x wTrue hT1).trans (evT1 x)
      -- Common match predicates
      obtain ⟨cb1, wTag1, eb1, lb1, hwTag1, evTag1⟩ := mk_eqConst ca (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
      obtain ⟨cb2, wTag3, eb2, lb2, hwTag3, evTag3⟩ := mk_eqConst cb1 (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 3 (by omega)
      obtain ⟨cb3, wAtt4, eb3, lb3, hwAtt4, evAtt4⟩ := mk_eqConst cb2 (ctx.pktWireVec k_att 0) (ctx.pktWireVec_lt _ _ _) 4 (by omega)
      obtain ⟨cb4, wAtt5, eb4, lb4, hwAtt5, evAtt5⟩ := mk_eqConst cb3 (ctx.pktWireVec k_att 0) (ctx.pktWireVec_lt _ _ _) 5 (by omega)
      obtain ⟨cb5, wF2_0, eb5, lb5, hwF2_0, evF2_0⟩ := mk_eqConst cb4 (ctx.pktWireVec k_att 2) (ctx.pktWireVec_lt _ _ _) 0 (by omega)
      obtain ⟨cb6, wF2_1, eb6, lb6, hwF2_1, evF2_1⟩ := mk_eqConst cb5 (ctx.pktWireVec k_att 2) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
      obtain ⟨cb7, wCid, eb7, lb7, hwCid, evCid⟩ := mk_eqVec cb6 (ctx.pktWireVec k_att 1) (ctx.pktWireVec k 1) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
      obtain ⟨cb8, wIdx, eb8, lb8, hwIdx, evIdx⟩ := mk_eqVec cb7 (ctx.pktWireVec k_att 3) (ctx.pktWireVec k 2) (ctx.pktWireVec_lt _ _ _) (ctx.pktWireVec_lt _ _ _)
      let eb18 := ((((((eb1.trans eb2).trans eb3).trans eb4).trans eb5).trans eb6).trans eb7).trans eb8
      have hpd0_b8 : ∀ b, pd0 b < ctx.ℓ + 1 + cb8.len := fun b => lt_of_lt_of_le (hpd0 b) (by have := (ea.trans eb18).le_len; omega)
      obtain ⟨cb9, wEdgeM, eb9, lb9, hwEdgeM, evEdgeM⟩ := mk_eqVec cb8 (ctx.pktWireVec k_att 4) pd0 (ctx.pktWireVec_lt _ _ _) hpd0_b8
      have hpd2_b9 : ∀ b, pd2 b < ctx.ℓ + 1 + cb9.len := fun b => lt_of_lt_of_le (hpd2 b) (by have := ((ea.trans eb18).trans eb9).le_len; omega)
      obtain ⟨cb10, wDirM, eb10, lb10, hwDirM, evDirM⟩ := mk_eqVec cb9 (ctx.pktWireVec k_att 5) pd2 (ctx.pktWireVec_lt _ _ _) hpd2_b9
      let eb110 := (eb18.trans eb9).trans eb10
      -- Arithmetic on w2 bits: f6 ≤ pd1, diff := pd1 - f6, diff < ownW, diff < f7, diff < w
      have hpd1_b10 : ∀ b, pd1 b < ctx.ℓ + 1 + cb10.len := fun b => lt_of_lt_of_le (hpd1 b) (by have := (ea.trans eb110).le_len; omega)
      obtain ⟨cc1, wLe6, ec1, lc1, hwLe6, evLe6⟩ :=
        mk_leVec cb10 (ctx.extVecW2 (ctx.pktWireVec k_att 6)) pd1 (ctx.extVecW2_lt (ctx.pktWireVec_lt _ _ _)) hpd1_b10
      have hpd1_c1 : ∀ b, pd1 b < ctx.ℓ + 1 + cc1.len := fun b => lt_of_lt_of_le (hpd1_b10 b) (by have := ec1.le_len; omega)
      obtain ⟨cc2, diffW, borW, ec2, lc2, hdiffW, _, evDiff⟩ :=
        mk_subVec cc1 pd1 (ctx.extVecW2 (ctx.pktWireVec k_att 6)) hpd1_c1 (ctx.extVecW2_lt (ctx.pktWireVec_lt _ _ _))
      have hOW_c2 : ∀ b, ownW k_att b < ctx.ℓ + 1 + cc2.len := fun b =>
        lt_of_lt_of_le (hOW k_att b) (by have := (((e1.trans ea).trans eb110).trans (ec1.trans ec2)).le_len; omega)
      obtain ⟨cc3, wLtOwn, ec3, lc3, hwLtOwn, evLtOwn⟩ :=
        mk_ltVec cc2 diffW (ctx.extVecW2 (ownW k_att)) hdiffW (ctx.extVecW2_lt hOW_c2)
      have hdiff_c3 : ∀ b, diffW b < ctx.ℓ + 1 + cc3.len := fun b => lt_of_lt_of_le (hdiffW b) (by have := ec3.le_len; omega)
      obtain ⟨cc4, wLtF7, ec4, lc4, hwLtF7, evLtF7⟩ :=
        mk_ltVec cc3 diffW (ctx.extVecW2 (ctx.pktWireVec k_att 7)) hdiff_c3 (ctx.extVecW2_lt (ctx.pktWireVec_lt _ _ _))
      have hTc4 : wTrue < ctx.ℓ + 1 + cc4.len :=
        lt_of_lt_of_le hTa (by have := (eb110.trans (((ec1.trans ec2).trans ec3).trans ec4)).le_len; omega)
      have evTc4 : ∀ x, cc4.eval x wTrue = true := fun x =>
        ((eb110.trans (((ec1.trans ec2).trans ec3).trans ec4)).eval_mono x wTrue hTa).trans (evTa x)
      have hdiff_c4 : ∀ b, diffW b < ctx.ℓ + 1 + cc4.len := fun b => lt_of_lt_of_le (hdiff_c3 b) (by have := ec4.le_len; omega)
      obtain ⟨cc5, wLtW, ec5, lc5, hwLtW, evLtW⟩ :=
        mk_ltVec cc4 diffW (ctx.constVecW wTrue ctx.w2 ctx.w) hdiff_c4 (ctx.constVecW_lt hTc4 _ _)
      -- Target edge = ownBase + resize(diffW) on eBits, and zb = selectBit (pkt 8) (diffW[0..w-1])
      let ec15 := (((ec1.trans ec2).trans ec3).trans ec4).trans ec5
      let e_ac5 := eb110.trans ec15
      have hOB_c5 : ∀ b, ownBase k_att b < ctx.ℓ + 1 + cc5.len := fun b =>
        lt_of_lt_of_le (hOB k_att b) (by have := ((e1.trans ea).trans e_ac5).le_len; omega)
      let diffE : Fin ctx.eBits → ℕ := fun b => if h : b.1 < ctx.w2 then diffW ⟨b.1, h⟩ else ctx.ℓ
      have hdiffE_c5 : ∀ b, diffE b < ctx.ℓ + 1 + cc5.len := fun b => by
        dsimp only [diffE]; split_ifs with h
        · exact lt_of_lt_of_le (hdiffW ⟨b.1, h⟩) (by have := ((ec3.trans ec4).trans ec5).le_len; omega)
        · omega
      obtain ⟨cc6, targEdgeW, carW, ec6, lc6, htargEdgeW, _, evTargEdge⟩ := mk_addVec cc5 (ownBase k_att) diffE hOB_c5 hdiffE_c5
      let diffLo : Fin ctx.w → ℕ := fun b => diffW ⟨b.1, by unfold w2; omega⟩
      have hdiffLo_c6 : ∀ b, diffLo b < ctx.ℓ + 1 + cc6.len := fun b =>
        lt_of_lt_of_le (hdiffW ⟨b.1, by unfold w2; omega⟩) (by have := (((ec3.trans ec4).trans ec5).trans ec6).le_len; omega)
      obtain ⟨cc7, zbCand, ec7, lc7, hzbCand, evZbCand⟩ :=
        mk_selectBit cc6 (ctx.pktWireVec k_att 8) (ctx.pktWireVec_lt _ _ _) diffLo hdiffLo_c6 (le_of_lt ctx.w_lt_pow_w)
      -- Assemble wMatchI and wMatchO using 10 binary gates!
      let e_ac7 := e_ac5.trans (ec6.trans ec7)
      have hlt_c7 : ∀ {c_src : BCirc ctx.ℓ} {w : ℕ}, c_src.Ext cc7 → w < ctx.ℓ + 1 + c_src.len → w < ctx.ℓ + 1 + cc7.len :=
        fun hE hw => lt_of_lt_of_le hw (by have := hE.le_len; omega)
      have e_b1_c7 : cb1.Ext cc7 := (((((((((eb2.trans eb3).trans eb4).trans eb5).trans eb6).trans eb7).trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b2_c7 : cb2.Ext cc7 := ((((((((eb3.trans eb4).trans eb5).trans eb6).trans eb7).trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b3_c7 : cb3.Ext cc7 := (((((((eb4.trans eb5).trans eb6).trans eb7).trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b4_c7 : cb4.Ext cc7 := ((((((eb5.trans eb6).trans eb7).trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b5_c7 : cb5.Ext cc7 := (((((eb6.trans eb7).trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b6_c7 : cb6.Ext cc7 := ((((eb7.trans eb8).trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b7_c7 : cb7.Ext cc7 := (((eb8.trans eb9).trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b8_c7 : cb8.Ext cc7 := ((eb9.trans eb10).trans ec15).trans (ec6.trans ec7)
      have e_b9_c7 : cb9.Ext cc7 := (eb10.trans ec15).trans (ec6.trans ec7)
      have e_b10_c7 : cb10.Ext cc7 := ec15.trans (ec6.trans ec7)
      have e_c1_c7 : cc1.Ext cc7 := ((((ec2.trans ec3).trans ec4).trans ec5).trans ec6).trans ec7
      have e_c3_c7 : cc3.Ext cc7 := ((ec4.trans ec5).trans ec6).trans ec7
      have e_c4_c7 : cc4.Ext cc7 := (ec5.trans ec6).trans ec7
      have e_c5_c7 : cc5.Ext cc7 := ec6.trans ec7
      -- origDisj = wTag1 && wF2_0 && wIdx && wEdgeM && wDirM
      -- auxDisj  = wTag3 && wF2_1 && wIdx
      -- disj     = origDisj || auxDisj
      -- matchI   = wAtt4 && ownFound k_att && wCid && disj && wLe6 && wLtOwn
      -- matchO   = wAtt5 && wCid && disj && wLe6 && wLtF7 && wLtW
      let origWs : Fin 5 → ℕ := ![wTag1, wF2_0, wIdx, wEdgeM, wDirM]
      have horigWs : ∀ j : Fin 5, origWs j < ctx.ℓ + 1 + cc7.len := by
        intro j; fin_cases j
        · exact hlt_c7 e_b1_c7 hwTag1
        · exact hlt_c7 e_b5_c7 hwF2_0
        · exact hlt_c7 e_b8_c7 hwIdx
        · exact hlt_c7 e_b9_c7 hwEdgeM
        · exact hlt_c7 e_b10_c7 hwDirM
      obtain ⟨cd1, wOrigD, ed1, ld1, hwOrigD, evOrigD⟩ := mk_andFold cc7 origWs horigWs
      let auxWs : Fin 3 → ℕ := ![wTag3, wF2_1, wIdx]
      have hauxWs : ∀ j : Fin 3, auxWs j < ctx.ℓ + 1 + cd1.len := by
        intro j; fin_cases j
        · exact lt_of_lt_of_le (hlt_c7 e_b2_c7 hwTag3) (by have := ed1.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_b6_c7 hwF2_1) (by have := ed1.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_b8_c7 hwIdx) (by have := ed1.le_len; omega)
      obtain ⟨cd2, wAuxD, ed2, ld2, hwAuxD, evAuxD⟩ := mk_andFold cd1 auxWs hauxWs
      have hwOrigD_2 : wOrigD < ctx.ℓ + 1 + cd2.len := lt_of_lt_of_le hwOrigD (by have := ed2.le_len; omega)
      obtain ⟨cd3, wDisj, ed3, ld3, hwDisj, evDisj⟩ := mk_bin cd2 (· || ·) wOrigD wAuxD hwOrigD_2 hwAuxD
      let ed13 := (ed1.trans ed2).trans ed3
      let mIWs : Fin 6 → ℕ := ![wAtt4, ownFound k_att, wCid, wDisj, wLe6, wLtOwn]
      have hmIWs : ∀ j : Fin 6, mIWs j < ctx.ℓ + 1 + cd3.len := by
        intro j; fin_cases j
        · exact lt_of_lt_of_le (hlt_c7 e_b3_c7 hwAtt4) (by have := ed13.le_len; omega)
        · exact lt_of_lt_of_le (hOF k_att) (by have := (((e1.trans ea).trans e_ac7).trans ed13).le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_b7_c7 hwCid) (by have := ed13.le_len; omega)
        · exact hwDisj
        · exact lt_of_lt_of_le (hlt_c7 e_c1_c7 hwLe6) (by have := ed13.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_c3_c7 hwLtOwn) (by have := ed13.le_len; omega)
      obtain ⟨cd4, wMatchI, ed4, ld4, hwMatchI, evMatchI⟩ := mk_andFold cd3 mIWs hmIWs
      let ed14 := ed13.trans ed4
      let mOWs : Fin 6 → ℕ := ![wAtt5, wCid, wDisj, wLe6, wLtF7, wLtW]
      have hmOWs : ∀ j : Fin 6, mOWs j < ctx.ℓ + 1 + cd4.len := by
        intro j; fin_cases j
        · exact lt_of_lt_of_le (hlt_c7 e_b4_c7 hwAtt5) (by have := ed14.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_b7_c7 hwCid) (by have := ed14.le_len; omega)
        · exact lt_of_lt_of_le hwDisj (by have := ed4.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_c1_c7 hwLe6) (by have := ed14.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_c4_c7 hwLtF7) (by have := ed14.le_len; omega)
        · exact lt_of_lt_of_le (hlt_c7 e_c5_c7 hwLtW) (by have := ed14.le_len; omega)
      obtain ⟨cd5, wMatchO, ed5, ld5, hwMatchO, evMatchO⟩ := mk_andFold cd4 mOWs hmOWs
      -- Update (rOut, rEdge, rZb): if matchI then (false, targEdgeW, false) else if matchO then (true, ePin, zbCand) else acc
      let ed15 := ed14.trans ed5
      let e_ad5 := e_ac7.trans ed15
      have hTd5 : wTrue < ctx.ℓ + 1 + cd5.len := lt_of_lt_of_le hTa (by have := e_ad5.le_len; omega)
      have evTd5 : ∀ x, cd5.eval x wTrue = true := fun x => (e_ad5.eval_mono x wTrue hTa).trans (evTa x)
      have hrOut1_d5 : rOut1 < ctx.ℓ + 1 + cd5.len := lt_of_lt_of_le hrOut1 (by have := e_ad5.le_len; omega)
      have hwMatchI_d5 : wMatchI < ctx.ℓ + 1 + cd5.len := lt_of_lt_of_le hwMatchI (by have := ed5.le_len; omega)
      obtain ⟨ce1, rOut_o, ee1, le1, hrOut_o, evOut_o⟩ := mk_mux cd5 wMatchO wTrue rOut1 hwMatchO hTd5 hrOut1_d5
      have hwMatchI_e1 : wMatchI < ctx.ℓ + 1 + ce1.len := lt_of_lt_of_le hwMatchI_d5 (by have := ee1.le_len; omega)
      obtain ⟨ce2, rOut2, ee2, le2, hrOut2, evOut2⟩ := mk_mux ce1 wMatchI ctx.ℓ rOut_o hwMatchI_e1 (by omega) hrOut_o
      -- rZb update
      have hwMatchO_e2 : wMatchO < ctx.ℓ + 1 + ce2.len := lt_of_lt_of_le hwMatchO (by have := (ee1.trans ee2).le_len; omega)
      have hzbCand_e2 : zbCand < ctx.ℓ + 1 + ce2.len := lt_of_lt_of_le hzbCand (by have := (ed15.trans (ee1.trans ee2)).le_len; omega)
      have hrZb1_e2 : rZb1 < ctx.ℓ + 1 + ce2.len := lt_of_lt_of_le hrZb1 (by have := (e_ad5.trans (ee1.trans ee2)).le_len; omega)
      obtain ⟨ce3, rZb_o, ee3, le3, hrZb_o, evZb_o⟩ := mk_mux ce2 wMatchO zbCand rZb1 hwMatchO_e2 hzbCand_e2 hrZb1_e2
      have hwMatchI_e3 : wMatchI < ctx.ℓ + 1 + ce3.len := lt_of_lt_of_le hwMatchI_e1 (by have := (ee2.trans ee3).le_len; omega)
      obtain ⟨ce4, rZb2, ee4, le4, hrZb2, evZb2⟩ := mk_mux ce3 wMatchI ctx.ℓ rZb_o hwMatchI_e3 (by omega) hrZb_o
      -- rEdge update
      let ee14 := ((ee1.trans ee2).trans ee3).trans ee4
      have hwMatchO_e4 : wMatchO < ctx.ℓ + 1 + ce4.len := lt_of_lt_of_le hwMatchO (by have := ee14.le_len; omega)
      have hTe4 : wTrue < ctx.ℓ + 1 + ce4.len := lt_of_lt_of_le hTd5 (by have := ee14.le_len; omega)
      have evTe4 : ∀ x, ce4.eval x wTrue = true := fun x => (ee14.eval_mono x wTrue hTd5).trans (evTd5 x)
      have hrEdge1_e4 : ∀ b, rEdge1 b < ctx.ℓ + 1 + ce4.len := fun b => lt_of_lt_of_le (hrEdge1 b) (by have := (e_ad5.trans ee14).le_len; omega)
      obtain ⟨ce5, rEdge_o, ee5, le5, hrEdge_o, evEdge_o⟩ :=
        mk_muxVec ce4 wMatchO (ctx.constVecW wTrue ctx.eBits (ctx.ePin k p').1) rEdge1 hwMatchO_e4 (ctx.constVecW_lt hTe4 _ _) hrEdge1_e4
      have hwMatchI_e5 : wMatchI < ctx.ℓ + 1 + ce5.len := lt_of_lt_of_le hwMatchI_e3 (by have := (ee4.trans ee5).le_len; omega)
      have htargEdge_e5 : ∀ b, targEdgeW b < ctx.ℓ + 1 + ce5.len := fun b =>
        lt_of_lt_of_le (htargEdgeW b) (by have := (((ec7.trans ed15).trans ee14).trans ee5).le_len; omega)
      obtain ⟨ce6, rEdge2, ee6, le6, hrEdge2, evEdge2⟩ := mk_muxVec ce5 wMatchI targEdgeW rEdge_o hwMatchI_e5 htargEdge_e5 hrEdge_o
      let e_step := e_ad5.trans ((ee14.trans ee5).trans ee6)
      refine ⟨ce6, rOut2, rEdge2, rZb2, ea.trans e_step, ?_,
        lt_of_lt_of_le hrOut2 (by have := (((ee3.trans ee4).trans ee5).trans ee6).le_len; omega),
        hrEdge2,
        lt_of_lt_of_le hrZb2 (by have := (ee5.trans ee6).le_len; omega),
        fun x => ?_⟩
      · have hmul : (m + 1) * Δstep = m * Δstep + Δstep := by ring
        have hsq : ctx.w * (2 * ctx.w + 5) = 2 * ctx.w ^ 2 + 5 * ctx.w := by ring
        dsimp only [Δstep, w2] at *
        omega
      · dsimp only
        rw [Fin.foldl_succ_last]; simp only [Fin.val_last, Fin.val_castSucc]
        obtain ⟨hpd0_v, hpd1_v, hpd2_v⟩ := evPD x
        obtain ⟨hof_v, hob_v, how_v⟩ := evOwn x k_att
        -- Evaluate diffW when f6 ≤ pd1
        have hdiff_eq : ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1 →
            bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) =
              (ctx.portDesc x k p').2.1 - ctx.pktVal x k_att 6 := by
          intro hle
          have hsub := evDiff x
          have ha_v : bitsToNat (fun b : Fin ctx.w2 => cc1.eval x (pd1 b)) = (ctx.portDesc x k p').2.1 := by
            rw [show (fun b => cc1.eval x (pd1 b)) = fun b => c1.eval x (pd1 b) from
              funext fun b => ((ea.trans eb110).trans ec1).eval_mono x (pd1 b) (hpd1 b), hpd1_v]
          have hb_v : bitsToNat (fun b : Fin ctx.w2 => cc1.eval x (ctx.extVecW2 (ctx.pktWireVec k_att 6) b)) =
              ctx.pktVal x k_att 6 := by
            rw [ctx.bitsToNat_extVecW2, ctx.bitsToNat_pktWireVec]
          rw [ha_v, hb_v] at hsub
          have hlt2 : bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < 2 ^ ctx.w2 := bitsToNat_lt _
          have hpd1_lt : (ctx.portDesc x k p').2.1 < 2 ^ ctx.w2 := by rw [← ha_v]; exact bitsToNat_lt _
          cases hbor : cc2.eval x borW <;> simp only [hbor, ↓reduceIte, Bool.false_eq_true, add_zero] at hsub <;> omega
        -- Evaluate wMatchI and wMatchO
        have hdisj_val : cd3.eval x wDisj =
            decide ((ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k_att 2 = 0 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 ∧
                     ctx.pktVal x k_att 4 = (ctx.portDesc x k p').1 ∧ ctx.pktVal x k_att 5 = (ctx.portDesc x k p').2.2) ∨
                    (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k_att 2 = 1 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2)) := by
          have ho : cd1.eval x wOrigD =
              decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k_att 2 = 0 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 ∧
                      ctx.pktVal x k_att 4 = (ctx.portDesc x k p').1 ∧ ctx.pktVal x k_att 5 = (ctx.portDesc x k p').2.2) := by
            rw [evOrigD]; refine decide_eq_decide.mpr ?_
            have h0 : cc7.eval x (origWs 0) = decide (ctx.pktVal x k 0 = 1) := by
              rw [show origWs 0 = wTag1 from rfl, e_b1_c7.eval_mono x wTag1 hwTag1, evTag1, ctx.bitsToNat_pktWireVec]
            have h1 : cc7.eval x (origWs 1) = decide (ctx.pktVal x k_att 2 = 0) := by
              rw [show origWs 1 = wF2_0 from rfl, e_b5_c7.eval_mono x wF2_0 hwF2_0, evF2_0, ctx.bitsToNat_pktWireVec]
            have h2 : cc7.eval x (origWs 2) = decide (ctx.pktVal x k_att 3 = ctx.pktVal x k 2) := by
              rw [show origWs 2 = wIdx from rfl, e_b8_c7.eval_mono x wIdx hwIdx, evIdx]
              refine decide_eq_decide.mpr ?_
              rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
            have h3 : cc7.eval x (origWs 3) = decide (ctx.pktVal x k_att 4 = (ctx.portDesc x k p').1) := by
              rw [show origWs 3 = wEdgeM from rfl, e_b9_c7.eval_mono x wEdgeM hwEdgeM, evEdgeM]
              refine decide_eq_decide.mpr ?_
              rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec,
                  show (fun b => cb8.eval x (pd0 b)) = fun b => c1.eval x (pd0 b) from funext fun b => (ea.trans eb18).eval_mono x (pd0 b) (hpd0 b), hpd0_v]
            have h4 : cc7.eval x (origWs 4) = decide (ctx.pktVal x k_att 5 = (ctx.portDesc x k p').2.2) := by
              rw [show origWs 4 = wDirM from rfl, e_b10_c7.eval_mono x wDirM hwDirM, evDirM]
              refine decide_eq_decide.mpr ?_
              rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec,
                  show (fun b => cb9.eval x (pd2 b)) = fun b => c1.eval x (pd2 b) from funext fun b => ((ea.trans eb18).trans eb9).eval_mono x (pd2 b) (hpd2 b), hpd2_v]
            constructor
            · intro hall
              exact ⟨of_decide_eq_true (h0 ▸ hall 0), of_decide_eq_true (h1 ▸ hall 1),
                     of_decide_eq_true (h2 ▸ hall 2), of_decide_eq_true (h3 ▸ hall 3), of_decide_eq_true (h4 ▸ hall 4)⟩
            · rintro ⟨a0, a1, a2, a3, a4⟩ j; fin_cases j
              · exact h0.trans (decide_eq_true a0)
              · exact h1.trans (decide_eq_true a1)
              · exact h2.trans (decide_eq_true a2)
              · exact h3.trans (decide_eq_true a3)
              · exact h4.trans (decide_eq_true a4)
          have ha_d : cd2.eval x wAuxD =
              decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k_att 2 = 1 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2) := by
            rw [evAuxD]; refine decide_eq_decide.mpr ?_
            have h0 : cd1.eval x (auxWs 0) = decide (ctx.pktVal x k 0 = 3) := by
              rw [show auxWs 0 = wTag3 from rfl, (e_b2_c7.trans ed1).eval_mono x wTag3 hwTag3, evTag3, ctx.bitsToNat_pktWireVec]
            have h1 : cd1.eval x (auxWs 1) = decide (ctx.pktVal x k_att 2 = 1) := by
              rw [show auxWs 1 = wF2_1 from rfl, (e_b6_c7.trans ed1).eval_mono x wF2_1 hwF2_1, evF2_1, ctx.bitsToNat_pktWireVec]
            have h2 : cd1.eval x (auxWs 2) = decide (ctx.pktVal x k_att 3 = ctx.pktVal x k 2) := by
              rw [show auxWs 2 = wIdx from rfl, (e_b8_c7.trans ed1).eval_mono x wIdx hwIdx, evIdx]
              refine decide_eq_decide.mpr ?_
              rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
            constructor
            · intro hall
              exact ⟨of_decide_eq_true (h0 ▸ hall 0), of_decide_eq_true (h1 ▸ hall 1), of_decide_eq_true (h2 ▸ hall 2)⟩
            · rintro ⟨a0, a1, a2⟩ j; fin_cases j
              · exact h0.trans (decide_eq_true a0)
              · exact h1.trans (decide_eq_true a1)
              · exact h2.trans (decide_eq_true a2)
          rw [evDisj, ed2.eval_mono x wOrigD hwOrigD, ho, ha_d]
          by_cases hA : ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k_att 2 = 0 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 ∧
              ctx.pktVal x k_att 4 = (ctx.portDesc x k p').1 ∧ ctx.pktVal x k_att 5 = (ctx.portDesc x k p').2.2 <;>
          by_cases hB : ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k_att 2 = 1 ∧ ctx.pktVal x k_att 3 = ctx.pktVal x k 2 <;>
          simp [hA, hB]
        have hle6_val : cc1.eval x wLe6 = decide (ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1) := by
          rw [evLe6, ctx.bitsToNat_extVecW2, ctx.bitsToNat_pktWireVec]
          rw [show (fun b => cb10.eval x (pd1 b)) = fun b => c1.eval x (pd1 b) from funext fun b => (ea.trans eb110).eval_mono x (pd1 b) (hpd1 b), hpd1_v]
        have hltOwn_val : cc3.eval x wLtOwn =
            decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < (ctx.bundleOwner x k_att).2.2) := by
          rw [evLtOwn, ctx.bitsToNat_extVecW2]
          rw [show (fun b => cc2.eval x (ownW k_att b)) = fun b => c0.eval x (ownW k_att b) from
            funext fun b => (((e1.trans ea).trans eb110).trans (ec1.trans ec2)).eval_mono x (ownW k_att b) (hOW k_att b), how_v]
        have hltF7_val : cc4.eval x wLtF7 =
            decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < ctx.pktVal x k_att 7) := by
          rw [evLtF7, ctx.bitsToNat_extVecW2, ctx.bitsToNat_pktWireVec]
          congr 1; congr 1; congr 1; funext b; exact ec3.eval_mono x (diffW b) (hdiffW b)
        have hltW_val : cc5.eval x wLtW =
            decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < ctx.w) := by
          rw [evLtW, ctx.bitsToNat_constVecW evTc4 x ctx.w2 ctx.w hw2_lt]
          congr 1; congr 1; congr 1; funext b; exact (ec3.trans ec4).eval_mono x (diffW b) (hdiffW b)
        have hmI_val : cd4.eval x wMatchI = ctx.matchInt x k p' k_att := by
          rw [evMatchI]; unfold matchInt; refine decide_eq_decide.mpr ?_
          have h0 : cd3.eval x (mIWs 0) = decide (ctx.pktVal x k_att 0 = 4) := by
            rw [show mIWs 0 = wAtt4 from rfl, (e_b3_c7.trans ed13).eval_mono x wAtt4 hwAtt4, evAtt4, ctx.bitsToNat_pktWireVec]
          have h1 : cd3.eval x (mIWs 1) = (ctx.bundleOwner x k_att).1 := by
            rw [show mIWs 1 = ownFound k_att from rfl, (((e1.trans ea).trans e_ac7).trans ed13).eval_mono x (ownFound k_att) (hOF k_att), hof_v]
          have h2 : cd3.eval x (mIWs 2) = decide (ctx.pktVal x k_att 1 = ctx.pktVal x k 1) := by
            rw [show mIWs 2 = wCid from rfl, (e_b7_c7.trans ed13).eval_mono x wCid hwCid, evCid]
            refine decide_eq_decide.mpr ?_
            rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
          have h3 : cd3.eval x (mIWs 3) = _ := hdisj_val
          have h4 : cd3.eval x (mIWs 4) = decide (ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1) := by
            rw [show mIWs 4 = wLe6 from rfl, (e_c1_c7.trans ed13).eval_mono x wLe6 hwLe6, hle6_val]
          have h5 : cd3.eval x (mIWs 5) = decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < (ctx.bundleOwner x k_att).2.2) := by
            rw [show mIWs 5 = wLtOwn from rfl, (e_c3_c7.trans ed13).eval_mono x wLtOwn hwLtOwn, hltOwn_val]
          constructor
          · intro hall
            have a4 : ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1 := of_decide_eq_true (h4 ▸ hall 4)
            have a5 := of_decide_eq_true (h5 ▸ hall 5)
            rw [hdiff_eq a4] at a5
            exact ⟨of_decide_eq_true (h0 ▸ hall 0), h1 ▸ hall 1, of_decide_eq_true (h2 ▸ hall 2),
                   of_decide_eq_true (h3 ▸ hall 3), a4, a5⟩
          · rintro ⟨a0, a1, a2, a3, a4, a5⟩ j; fin_cases j
            · exact h0.trans (decide_eq_true a0)
            · exact h1.trans a1
            · exact h2.trans (decide_eq_true a2)
            · exact h3.trans (decide_eq_true a3)
            · exact h4.trans (decide_eq_true a4)
            · change cd3.eval x (mIWs 5) = true; rw [h5, hdiff_eq a4]; exact decide_eq_true a5
        have hmO_val : cd5.eval x wMatchO = ctx.matchOut x k p' k_att := by
          rw [evMatchO]; unfold matchOut; refine decide_eq_decide.mpr ?_
          have h0 : cd4.eval x (mOWs 0) = decide (ctx.pktVal x k_att 0 = 5) := by
            rw [show mOWs 0 = wAtt5 from rfl, (e_b4_c7.trans ed14).eval_mono x wAtt5 hwAtt5, evAtt5, ctx.bitsToNat_pktWireVec]
          have h1 : cd4.eval x (mOWs 1) = decide (ctx.pktVal x k_att 1 = ctx.pktVal x k 1) := by
            rw [show mOWs 1 = wCid from rfl, (e_b7_c7.trans ed14).eval_mono x wCid hwCid, evCid]
            refine decide_eq_decide.mpr ?_
            rw [← bitsToNat_eq_iff, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
          have h2 : cd4.eval x (mOWs 2) = _ := (ed4.eval_mono x wDisj hwDisj).trans hdisj_val
          have h3 : cd4.eval x (mOWs 3) = decide (ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1) := by
            rw [show mOWs 3 = wLe6 from rfl, (e_c1_c7.trans ed14).eval_mono x wLe6 hwLe6, hle6_val]
          have h4 : cd4.eval x (mOWs 4) = decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < ctx.pktVal x k_att 7) := by
            rw [show mOWs 4 = wLtF7 from rfl, (e_c4_c7.trans ed14).eval_mono x wLtF7 hwLtF7, hltF7_val]
          have h5 : cd4.eval x (mOWs 5) = decide (bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < ctx.w) := by
            rw [show mOWs 5 = wLtW from rfl, (e_c5_c7.trans ed14).eval_mono x wLtW hwLtW, hltW_val]
          constructor
          · intro hall
            have a3 : ctx.pktVal x k_att 6 ≤ (ctx.portDesc x k p').2.1 := of_decide_eq_true (h3 ▸ hall 3)
            have a4 := of_decide_eq_true (h4 ▸ hall 4)
            have a5 := of_decide_eq_true (h5 ▸ hall 5)
            rw [hdiff_eq a3] at a4 a5
            exact ⟨of_decide_eq_true (h0 ▸ hall 0), of_decide_eq_true (h1 ▸ hall 1),
                   of_decide_eq_true (h2 ▸ hall 2), a3, a4, a5⟩
          · rintro ⟨a0, a1, a2, a3, a4, a5⟩ j; fin_cases j
            · exact h0.trans (decide_eq_true a0)
            · exact h1.trans (decide_eq_true a1)
            · exact h2.trans (decide_eq_true a2)
            · exact h3.trans (decide_eq_true a3)
            · change cd4.eval x (mOWs 4) = true; rw [h4, hdiff_eq a3]; exact decide_eq_true a4
            · change cd4.eval x (mOWs 5) = true; rw [h5, hdiff_eq a3]; exact decide_eq_true a5
        -- Now evaluate updated outputs (rOut2, rZb2, rEdge2)
        obtain ⟨heo, hezb, heed⟩ := eva x
        have hOut_eq : ce6.eval x rOut2 =
            if ctx.matchInt x k p' k_att then false
            else if ctx.matchOut x k p' k_att then true else ca.eval x rOut1 := by
          rw [(((ee3.trans ee4).trans ee5).trans ee6).eval_mono x rOut2 hrOut2, evOut2,
              (ed5.trans ee1).eval_mono x wMatchI hwMatchI, hmI_val, ctx.eval_false ce1 x, evOut_o,
              hmO_val, evTd5 x, e_ad5.eval_mono x rOut1 hrOut1]
        have hZb_eq : ce6.eval x rZb2 =
            if ctx.matchInt x k p' k_att then false
            else if ctx.matchOut x k p' k_att then cc7.eval x zbCand else ca.eval x rZb1 := by
          rw [(ee5.trans ee6).eval_mono x rZb2 hrZb2, evZb2,
              (ed5.trans ((ee1.trans ee2).trans ee3)).eval_mono x wMatchI hwMatchI, hmI_val,
              ctx.eval_false ce3 x, evZb_o, (ee1.trans ee2).eval_mono x wMatchO hwMatchO, hmO_val,
              (ed15.trans (ee1.trans ee2)).eval_mono x zbCand hzbCand,
              (e_ad5.trans (ee1.trans ee2)).eval_mono x rZb1 hrZb1]
        have hEdge_eq : ∀ b : Fin ctx.eBits, ce6.eval x (rEdge2 b) =
            if ctx.matchInt x k p' k_att then cc6.eval x (targEdgeW b)
            else if ctx.matchOut x k p' k_att then Nat.testBit (ctx.ePin k p').1 b.1 else ca.eval x (rEdge1 b) := by
          intro b
          rw [evEdge2, (ed5.trans (ee14.trans ee5)).eval_mono x wMatchI hwMatchI, hmI_val,
              (((ec7.trans ed15).trans ee14).trans ee5).eval_mono x (targEdgeW b) (htargEdgeW b),
              evEdge_o, ee14.eval_mono x wMatchO hwMatchO, hmO_val,
              ctx.eval_constVecW evTe4 x ctx.eBits (ctx.ePin k p').1 b,
              (e_ad5.trans ee14).eval_mono x (rEdge1 b) (hrEdge1 b)]
        dsimp only [k_att] at hOut_eq hZb_eq hEdge_eq hdiff_eq hOB hOF hOW evTargEdge evZbCand ⊢
        by_cases hI : ctx.matchInt x k p' ⟨m, hm⟩ = true
        · simp only [hI, ite_true] at hOut_eq hZb_eq hEdge_eq ⊢
          refine ⟨hOut_eq, hZb_eq, fun hval => ?_⟩
          have hfeq : (fun b : Fin ctx.eBits => ce6.eval x (rEdge2 b)) = fun b => cc6.eval x (targEdgeW b) :=
            funext hEdge_eq
          rw [hfeq]
          -- Prove bitsToNat targEdgeW = ownBase + diff using validBit x = true
          have hmI_prop := hI
          simp only [matchInt, decide_eq_true_eq] at hmI_prop
          obtain ⟨_, hown1, _, _, hle6, hoff_lt⟩ := hmI_prop
          have hown_sp := ctx.bundleOwner_spec x ⟨m, hm⟩ hown1
          simp only [validBit, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hWle : (ctx.bundleOwner x ⟨m, hm⟩).2.2 ≤ ctx.M_W := by
            rw [hown_sp.2.2.2]; exact (hval.1.2 (ctx.bundleOwner x ⟨m, hm⟩).2.1 hown_sp.1).1
          have hoff_mw : (ctx.portDesc x k p').2.1 - ctx.pktVal x ⟨m, hm⟩ 6 < ctx.M_W := by omega
          have hsum_lt : ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x ⟨m, hm⟩).2.1.1 * ctx.M_W +
              ((ctx.portDesc x k p').2.1 - ctx.pktVal x ⟨m, hm⟩ 6) < 2 ^ ctx.eBits :=
            lt_trans (ctx.eBundle_lt (ctx.bundleOwner x ⟨m, hm⟩).2.1 ⟨_, hoff_mw⟩) ctx.E_tot_lt_pow_eBits
          have hdiff_lt_e : bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < 2 ^ ctx.eBits := by
            rw [hdiff_eq hle6]; omega
          have hadd := evTargEdge x
          have ha_add : bitsToNat (fun b : Fin ctx.eBits => cc5.eval x (ownBase ⟨m, hm⟩ b)) =
              ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x ⟨m, hm⟩).2.1.1 * ctx.M_W := by
            rw [show (fun b => cc5.eval x (ownBase ⟨m, hm⟩ b)) = fun b => c0.eval x (ownBase ⟨m, hm⟩ b) from
              funext fun b => ((e1.trans ea).trans e_ac5).eval_mono x (ownBase ⟨m, hm⟩ b) (hOB ⟨m, hm⟩ b), hob_v]
          have hb_add : bitsToNat (fun b : Fin ctx.eBits => cc5.eval x (diffE b)) =
              (ctx.portDesc x k p').2.1 - ctx.pktVal x ⟨m, hm⟩ 6 := by
            have heq_f : (fun b : Fin ctx.eBits => cc5.eval x (diffE b)) =
                fun b : Fin ctx.eBits => if h : b.1 < ctx.w2 then cc2.eval x (diffW ⟨b.1, h⟩) else false := by
              funext b; dsimp only [diffE]; split_ifs with h
              · exact ((ec3.trans ec4).trans ec5).eval_mono x (diffW ⟨b.1, h⟩) (hdiffW _)
              · exact ctx.eval_false cc5 x
            rw [heq_f, bitsToNat_resize _ hdiff_lt_e, hdiff_eq hle6]
          rw [ha_add, hb_add] at hadd
          cases hcar : cc6.eval x carW <;> simp only [hcar, ↓reduceIte, Bool.false_eq_true, add_zero] at hadd <;> omega
        · simp only [hI, Bool.false_eq_true, ite_false] at hOut_eq hZb_eq hEdge_eq ⊢
          by_cases hO : ctx.matchOut x k p' ⟨m, hm⟩ = true
          · simp only [hO, ite_true] at hOut_eq hZb_eq hEdge_eq ⊢
            refine ⟨hOut_eq, ?_, fun _ => ?_⟩
            · rw [hZb_eq, evZbCand]
              have hmO_prop := hO; simp only [matchOut, decide_eq_true_eq] at hmO_prop
              obtain ⟨_, _, _, hle6, _, hoff_w⟩ := hmO_prop
              have hlo_v : bitsToNat (fun b : Fin ctx.w => cc6.eval x (diffLo b)) =
                  (ctx.portDesc x k p').2.1 - ctx.pktVal x ⟨m, hm⟩ 6 := by
                have hdiff_lt_w : bitsToNat (fun b : Fin ctx.w2 => cc2.eval x (diffW b)) < 2 ^ ctx.w := by
                  rw [hdiff_eq hle6]; exact lt_trans hoff_w ctx.w_lt_pow_w
                have heq_lo : (fun b : Fin ctx.w => cc6.eval x (diffLo b)) =
                    fun b : Fin ctx.w => if h : b.1 < ctx.w2 then cc2.eval x (diffW ⟨b.1, h⟩) else false := by
                  funext b; dsimp only [diffLo]; rw [dif_pos (by unfold w2; omega)]
                  exact (((ec3.trans ec4).trans ec5).trans ec6).eval_mono x (diffW ⟨b.1, _⟩) (hdiffW _)
                rw [heq_lo, bitsToNat_resize _ hdiff_lt_w, hdiff_eq hle6]
              rw [hlo_v, dif_pos hoff_w, dif_pos hoff_w]
              exact ctx.eval_input cc6 x (ctx.pktWire ⟨m, hm⟩ 8 ⟨_, hoff_w⟩)
            · rw [show (fun b : Fin ctx.eBits => ce6.eval x (rEdge2 b)) = fun b => Nat.testBit (ctx.ePin k p').1 b.1 from funext hEdge_eq]
              exact bitsToNat_testBit ctx.eBits (ctx.ePin k p').1 (lt_trans (ctx.ePin k p').2 ctx.E_tot_lt_pow_eBits)
          · simp only [hO, Bool.false_eq_true, ite_false] at hOut_eq hZb_eq hEdge_eq ⊢
            refine ⟨hOut_eq.trans heo, hZb_eq.trans hezb, fun hval => ?_⟩
            rw [show (fun b : Fin ctx.eBits => ce6.eval x (rEdge2 b)) = fun b => ca.eval x (rEdge1 b) from funext hEdge_eq]
            exact heed hval
  obtain ⟨c', rOut, rEdge, rZb, e', l', hrOut, hrEdge, hrZb, ev'⟩ := hloop ctx.N_pkt le_rfl
  exact ⟨c', rOut, rEdge, rZb, e1.trans e', by dsimp only [Δstep] at l'; omega, hrOut, hrEdge, hrZb, ev'⟩

/-- Step 4.4b: Build `portRoute` wires for ALL `(k : Fin ctx.N_pkt, p' : Fin ctx.M_ext)`. -/
private lemma build_portRoutes (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true)
    (ownFound : Fin ctx.N_pkt → ℕ)
    (ownBase : Fin ctx.N_pkt → Fin ctx.eBits → ℕ)
    (ownW : Fin ctx.N_pkt → Fin ctx.w → ℕ)
    (hOF : ∀ k_att, ownFound k_att < ctx.ℓ + 1 + c0.len)
    (hOB : ∀ k_att b, ownBase k_att b < ctx.ℓ + 1 + c0.len)
    (hOW : ∀ k_att b, ownW k_att b < ctx.ℓ + 1 + c0.len)
    (evOwn : ∀ x k_att,
      c0.eval x (ownFound k_att) = (ctx.bundleOwner x k_att).1 ∧
      bitsToNat (fun b : Fin ctx.eBits => c0.eval x (ownBase k_att b)) =
        ctx.N_pkt * (ctx.M_E + ctx.M_ext) + (ctx.bundleOwner x k_att).2.1.1 * ctx.M_W ∧
      bitsToNat (fun b : Fin ctx.w => c0.eval x (ownW k_att b)) = (ctx.bundleOwner x k_att).2.2) :
    ∃ (c' : BCirc ctx.ℓ)
      (rIsOut : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ)
      (rEdge : Fin ctx.N_pkt → Fin ctx.M_ext → Fin ctx.eBits → ℕ)
      (rZeta : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ),
      c0.Ext c' ∧
      c'.len ≤ c0.len + ctx.N_pkt * ctx.M_ext *
        ((ctx.H + 1) * (15 * ctx.w + 25) + ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120)) ∧
      (∀ k p', rIsOut k p' < ctx.ℓ + 1 + c'.len) ∧
      (∀ k p' b, rEdge k p' b < ctx.ℓ + 1 + c'.len) ∧
      (∀ k p', rZeta k p' < ctx.ℓ + 1 + c'.len) ∧
      ∀ x k p',
        c'.eval x (rIsOut k p') = (ctx.portRoute x k p').2.1 ∧
        c'.eval x (rZeta k p') = (ctx.portRoute x k p').2.2.2.2 ∧
        (ctx.validBit x = true →
          bitsToNat (fun b : Fin ctx.eBits => c'.eval x (rEdge k p' b)) = (ctx.portRoute x k p').2.2.2.1) := by
  let Δ1 := (ctx.H + 1) * (15 * ctx.w + 25) + ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120)
  let α := (Fin ctx.M_ext → ℕ) × (Fin ctx.M_ext → Fin ctx.eBits → ℕ) × (Fin ctx.M_ext → ℕ)
  obtain ⟨c', arr, e, l, harr⟩ :=
    mk_fin_array (Δ := ctx.M_ext * Δ1) (α := α) c0
      (P := fun c k res =>
        (∀ p', res.1 p' < ctx.ℓ + 1 + c.len) ∧
        (∀ p' b, res.2.1 p' b < ctx.ℓ + 1 + c.len) ∧
        (∀ p', res.2.2 p' < ctx.ℓ + 1 + c.len) ∧
        ∀ x p',
          c.eval x (res.1 p') = (ctx.portRoute x k p').2.1 ∧
          c.eval x (res.2.2 p') = (ctx.portRoute x k p').2.2.2.2 ∧
          (ctx.validBit x = true →
            bitsToNat (fun b : Fin ctx.eBits => c.eval x (res.2.1 p' b)) = (ctx.portRoute x k p').2.2.2.1))
      (fun k res he ⟨h1, h2, h3, ev⟩ =>
        ⟨fun p' => lt_of_lt_of_le (h1 p') (by have := he.le_len; omega),
         fun p' b => lt_of_lt_of_le (h2 p' b) (by have := he.le_len; omega),
         fun p' => lt_of_lt_of_le (h3 p') (by have := he.le_len; omega),
         fun x p' => by
           have hev := ev x p'
           refine ⟨(he.eval_mono x _ (h1 p')).trans hev.1, (he.eval_mono x _ (h3 p')).trans hev.2.1, fun hval => ?_⟩
           rw [show (fun b => _ ) = fun b => _ from funext fun b => he.eval_mono x _ (h2 p' b)]
           exact hev.2.2 hval⟩)
      (fun k ca hea => by
        let β := ℕ × (Fin ctx.eBits → ℕ) × ℕ
        obtain ⟨cb, arrP, eb, lb, harrP⟩ :=
          mk_fin_array (Δ := Δ1) (α := β) ca
            (P := fun c p' res =>
              res.1 < ctx.ℓ + 1 + c.len ∧ (∀ b, res.2.1 b < ctx.ℓ + 1 + c.len) ∧ res.2.2 < ctx.ℓ + 1 + c.len ∧
              ∀ x,
                c.eval x res.1 = (ctx.portRoute x k p').2.1 ∧
                c.eval x res.2.2 = (ctx.portRoute x k p').2.2.2.2 ∧
                (ctx.validBit x = true →
                  bitsToNat (fun b : Fin ctx.eBits => c.eval x (res.2.1 b)) = (ctx.portRoute x k p').2.2.2.1))
            (fun p' res he ⟨h1, h2, h3, ev⟩ =>
              ⟨lt_of_lt_of_le h1 (by have := he.le_len; omega),
               fun b => lt_of_lt_of_le (h2 b) (by have := he.le_len; omega),
               lt_of_lt_of_le h3 (by have := he.le_len; omega),
               fun x => by
                 have hev := ev x
                 refine ⟨(he.eval_mono x _ h1).trans hev.1, (he.eval_mono x _ h3).trans hev.2.1, fun hval => ?_⟩
                 rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h2 b)]
                 exact hev.2.2 hval⟩)
            (fun p' c_i hei => by
              have e0i := hea.trans hei
              obtain ⟨c_o, rO, rE, rZ, eo, lo, hrO, hrE, hrZ, evo⟩ :=
                ctx.build_portRoute_one c_i wTrue
                  (lt_of_lt_of_le hT (by have := e0i.le_len; omega))
                  (fun x => (e0i.eval_mono x wTrue hT).trans (evT x))
                  ownFound ownBase ownW
                  (fun ka => lt_of_lt_of_le (hOF ka) (by have := e0i.le_len; omega))
                  (fun ka b => lt_of_lt_of_le (hOB ka b) (by have := e0i.le_len; omega))
                  (fun ka b => lt_of_lt_of_le (hOW ka b) (by have := e0i.le_len; omega))
                  (fun x ka => by
                    obtain ⟨a1, a2, a3⟩ := evOwn x ka
                    exact ⟨(e0i.eval_mono x _ (hOF ka)).trans a1,
                      by rw [show (fun b => c_i.eval x (ownBase ka b)) = fun b => c0.eval x (ownBase ka b) from
                        funext fun b => e0i.eval_mono x _ (hOB ka b)]; exact a2,
                      by rw [show (fun b => c_i.eval x (ownW ka b)) = fun b => c0.eval x (ownW ka b) from
                        funext fun b => e0i.eval_mono x _ (hOW ka b)]; exact a3⟩)
                  k p'
              exact ⟨c_o, (rO, rE, rZ), eo, by dsimp only [Δ1]; omega, hrO, hrE, hrZ, evo⟩)
        exact ⟨cb, (fun p' => (arrP p').1, fun p' => (arrP p').2.1, fun p' => (arrP p').2.2), eb, lb,
          fun p' => (harrP p').1, fun p' => (harrP p').2.1, fun p' => (harrP p').2.2.1, fun x p' => (harrP p').2.2.2 x⟩)
  refine ⟨c', fun k => (arr k).1, fun k => (arr k).2.1, fun k => (arr k).2.2, e, ?_,
    fun k => (harr k).1, fun k => (harr k).2.1, fun k => (harr k).2.2.1, fun x k => (harr k).2.2.2 x⟩
  have hmul : ctx.N_pkt * (ctx.M_ext * Δ1) = ctx.N_pkt * ctx.M_ext * Δ1 := by ring
  dsimp only [Δ1] at hmul l ⊢; omega

/-- Step 4.5: Build `rootTabW k i idx` computing the `{0,1}` bit of `ctx.rootVertTable x k i (fin8ToA idx)`. -/
private lemma build_rootTabs (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true) :
    ∃ (c' : BCirc ctx.ℓ) (rootTabW : Fin ctx.N_pkt → Fin ctx.nV_r → Fin 8 → ℕ),
      c0.Ext c' ∧
      c'.len ≤ c0.len + ctx.N_pkt * (2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab))) ∧
      (∀ k i idx, rootTabW k i idx < ctx.ℓ + 1 + c'.len) ∧
      ∀ x k i idx,
        (if c'.eval x (rootTabW k i idx) then (1 : ZMod p) else 0) =
          ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩) := by
  have h6 := ctx.six_lt_two_pow_w
  let nP := Nat.clog 2 (ctx.numPos0 + 1)
  let ℓ_tab := nP + ctx.ν + ctx.w + 3
  obtain ⟨c', arr, e, l, harr⟩ :=
    mk_fin_array (Δ := 2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab)))
      (α := Fin ctx.nV_r → Fin 8 → ℕ) c0
      (P := fun c k f =>
        (∀ i idx, f i idx < ctx.ℓ + 1 + c.len) ∧
        ∀ x i idx,
          (if c.eval x (f i idx) then (1 : ZMod p) else 0) =
            ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩))
      (fun k f he ⟨h1, ev⟩ =>
        ⟨fun i idx => lt_of_lt_of_le (h1 i idx) (by have := he.le_len; omega),
         fun x i idx => by rw [he.eval_mono x (f i idx) (h1 i idx)]; exact ev x i idx⟩)
      (fun k ca hea => by
        obtain ⟨cb, wHasD, eb, lb, hwHasD, evHasD⟩ := mk_eqConst ca (ctx.pktWireVec k 5) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
        obtain ⟨cc, arrI, ec, lc, harrI⟩ :=
          mk_fin_array (Δ := 8 * (ctx.w + ctx.g_tab)) (α := Fin 8 → ℕ) cb
            (P := fun c i g =>
              (∀ idx, g idx < ctx.ℓ + 1 + c.len) ∧
              ∀ x idx,
                (if c.eval x (g idx) then (1 : ZMod p) else 0) =
                  ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩))
            (fun i g he ⟨h1, ev⟩ =>
              ⟨fun idx => lt_of_lt_of_le (h1 idx) (by have := he.le_len; omega),
               fun x idx => by rw [he.eval_mono x (g idx) (h1 idx)]; exact ev x idx⟩)
            (fun i c_i hei => by
              obtain ⟨c_o, arrA, eo, lo, harrA⟩ :=
                mk_fin_array (Δ := ctx.w + ctx.g_tab) (α := ℕ) c_i
                  (P := fun c idx w =>
                    w < ctx.ℓ + 1 + c.len ∧
                    ∀ x, (if c.eval x w then (1 : ZMod p) else 0) =
                      ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩))
                  (fun idx w he ⟨hw, ev⟩ =>
                    ⟨lt_of_lt_of_le hw (by have := he.le_len; omega),
                     fun x => by rw [he.eval_mono x w hw]; exact ev x⟩)
                  (fun idx c_j hej => by
                    let e_b_j := hei.trans hej
                    let e_0_j := (hea.trans eb).trans e_b_j
                    let kData := k.1 + 1 + (ctx.rowOf i).1
                    obtain ⟨c_d, dataW, ed, ld, hdataW⟩ :=
                      mk_fin_array (Δ := 1) (α := ℕ) c_j
                        (P := fun c b w => w < ctx.ℓ + 1 + c.len ∧
                          ∀ x, c.eval x w =
                            if hkD : decide (ctx.pktVal x k 5 = 1) = true ∧ kData < ctx.N_pkt then
                              ctx.pktBit x ⟨kData, hkD.2⟩ 8 b
                            else false)
                        (fun b w he ⟨hw, ev⟩ =>
                          ⟨lt_of_lt_of_le hw (by have := he.le_len; omega),
                           fun x => (he.eval_mono x w hw).trans (ev x)⟩)
                        (fun b c_b heb => by
                          by_cases hklt : kData < ctx.N_pkt
                          · have hwHD : wHasD < ctx.ℓ + 1 + c_b.len :=
                              lt_of_lt_of_le hwHasD (by have := (e_b_j.trans heb).le_len; omega)
                            have hpw : (ctx.pktWire ⟨kData, hklt⟩ 8 b).1 < ctx.ℓ + 1 + c_b.len :=
                              ctx.pktWireVec_lt c_b ⟨kData, hklt⟩ 8 b
                            obtain ⟨c_b', wB, eb', lb', hwB, evB⟩ := mk_bin c_b (· && ·) wHasD (ctx.pktWire ⟨kData, hklt⟩ 8 b).1 hwHD hpw
                            refine ⟨c_b', wB, eb', lb', hwB, fun x => ?_⟩
                            rw [evB, (e_b_j.trans heb).eval_mono x wHasD hwHasD, evHasD, ctx.bitsToNat_pktWireVec,
                                ctx.eval_input c_b x (ctx.pktWire ⟨kData, hklt⟩ 8 b)]
                            by_cases hd : ctx.pktVal x k 5 = 1
                            · simp only [hd, decide_true, Bool.true_and, hklt, and_self, dite_true]; rfl
                            · simp only [hd, decide_false, Bool.false_and, Bool.false_eq_true, false_and, dite_false]
                          · refine ⟨c_b, ctx.ℓ, BCirc.Ext.refl c_b, by omega, by omega, fun x => ?_⟩
                            rw [ctx.eval_false c_b x, dif_neg (fun h => hklt h.2)])
                    have hTd : wTrue < ctx.ℓ + 1 + c_d.len := lt_of_lt_of_le hT (by have := (e_0_j.trans ed).le_len; omega)
                    have evTd : ∀ x, c_d.eval x wTrue = true := fun x => ((e_0_j.trans ed).eval_mono x wTrue hT).trans (evT x)
                    let inpW : Fin ℓ_tab → ℕ := fun j =>
                      if _h1 : j.1 < nP then ctx.constBitW wTrue (Nat.testBit (ctx.posOf i).1 j.1)
                      else if _h2 : j.1 < nP + ctx.s_exp then ctx.constBitW wTrue (Nat.testBit (ctx.rowOf i).1 (j.1 - nP))
                      else if h3 : j.1 < nP + ctx.ν then
                        (ctx.pktWire k 4 ⟨j.1 - (nP + ctx.s_exp), by have := ctx.hμw; omega⟩).1
                      else if h4 : j.1 < nP + ctx.ν + ctx.w then
                        dataW ⟨j.1 - (nP + ctx.ν), by omega⟩
                      else
                        let q := j.1 - (nP + ctx.ν + ctx.w)
                        if hq : q < ctx.deg_r i then
                          ctx.constBitW wTrue (fin8ToA idx ⟨q, lt_of_lt_of_le hq (ctx.hdeg_r i)⟩)
                        else ctx.ℓ
                    have hinpW : ∀ j : Fin ℓ_tab, inpW j < ctx.ℓ + 1 + c_d.len := fun j => by
                      dsimp only [inpW]
                      split_ifs with h1 h2 h3 h4 hq
                      · exact ctx.constBitW_lt hTd _
                      · exact ctx.constBitW_lt hTd _
                      · exact ctx.pktWireVec_lt c_d k 4 _
                      · exact (hdataW _).1
                      · exact ctx.constBitW_lt hTd _
                      · omega
                    obtain ⟨c_z, wireMap, ez, lz, hwm, evwm⟩ :=
                      mk_inlineCirc c_d ctx.in1 ctx.in2 ctx.hin1 ctx.hin2 ctx.gateFn inpW hinpW
                    refine ⟨c_z, wireMap ctx.tabOut, ed.trans ez, by omega, hwm ctx.tabOut, fun x => ?_⟩
                    rw [evwm x ctx.tabOut]
                    unfold rootVertTable
                    refine congrArg (fun (b : Bool) => if b then (1 : ZMod p) else 0) (congrFun (congrArg (Fin.foldl ctx.g_tab _) ?_) ctx.tabOut)
                    funext j
                    by_cases hj : j.1 < ℓ_tab
                    · rw [dif_pos hj, dif_pos hj]
                      dsimp only [inpW, nP, ℓ_tab]
                      by_cases h1 : j.1 < Nat.clog 2 (ctx.numPos0 + 1)
                      · simp only [dif_pos h1]; exact ctx.eval_constBitW evTd x _
                      · simp only [dif_neg h1]
                        by_cases h2 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.s_exp
                        · simp only [dif_pos h2]; exact ctx.eval_constBitW evTd x _
                        · simp only [dif_neg h2]
                          by_cases h3 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν
                          · simp only [dif_pos h3]; exact ctx.eval_input c_d x _
                          · simp only [dif_neg h3]
                            by_cases h4 : j.1 < Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w
                            · simp only [dif_pos h4]; exact (hdataW ⟨j.1 - (Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν), by omega⟩).2 x
                            · simp only [dif_neg h4]
                              by_cases hq : j.1 - (Nat.clog 2 (ctx.numPos0 + 1) + ctx.ν + ctx.w) < ctx.deg_r i
                              · simp only [dif_pos hq]; exact ctx.eval_constBitW evTd x _
                              · simp only [dif_neg hq]; exact ctx.eval_false c_d x
                    · rw [dif_neg hj, dif_neg hj])
              exact ⟨c_o, arrA, eo, by omega, fun idx => (harrA idx).1, fun x idx => (harrA idx).2 x⟩)
        exact ⟨cc, arrI, eb.trans ec, by omega, fun i => (harrI i).1, fun x i => (harrI i).2 x⟩)
  exact ⟨c', arr, e, l, fun k => (harr k).1, fun x k => (harr k).2 x⟩

/-- Step 4.6a: Precompute member selectors, kill-vertex activity bits, and pin targets. -/
private lemma build_netSelectors (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true)
    (wValid : ℕ) (hVal : wValid < ctx.ℓ + 1 + c0.len) (evVal : ∀ x, c0.eval x wValid = ctx.validBit x)
    (rIsOut : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ)
    (rZeta : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ)
    (hrO : ∀ k p', rIsOut k p' < ctx.ℓ + 1 + c0.len)
    (hrZ : ∀ k p', rZeta k p' < ctx.ℓ + 1 + c0.len)
    (evR : ∀ x k p',
      c0.eval x (rIsOut k p') = (ctx.portRoute x k p').2.1 ∧
      c0.eval x (rZeta k p') = (ctx.portRoute x k p').2.2.2.2) :
    ∃ (c5 : BCirc ctx.ℓ)
      (origSel : Fin ctx.N_pkt → Fin ctx.H → ℕ × ℕ)
      (auxSel : Fin ctx.N_pkt → Fin ctx.numAuxTypes → ℕ × ℕ)
      (privActW : Fin ctx.N_pkt → Fin ctx.M_E → ℕ)
      (bundActW : Fin ctx.N_pkt → Fin ctx.M_W → ℕ)
      (pinW : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ × ℕ),
      c0.Ext c5 ∧
      c5.len ≤ c0.len +
        ctx.N_pkt * (ctx.H * (4 * ctx.w + 8)) +
        ctx.N_pkt * (ctx.numAuxTypes * (4 * ctx.w + 8)) +
        ctx.N_pkt * (ctx.M_E * (ctx.numAuxTypes + 3)) +
        ctx.N_pkt * (ctx.M_W * (6 * ctx.w + 8)) +
        ctx.N_pkt * (ctx.M_ext * 3) ∧
      (∀ k v, (origSel k v).1 < ctx.ℓ + 1 + c5.len ∧ (origSel k v).2 < ctx.ℓ + 1 + c5.len) ∧
      (∀ x k v,
        c5.eval x (origSel k v).1 = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1) ∧
        c5.eval x (origSel k v).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1))) ∧
      (∀ k a, (auxSel k a).1 < ctx.ℓ + 1 + c5.len ∧ (auxSel k a).2 < ctx.ℓ + 1 + c5.len) ∧
      (∀ x k a,
        c5.eval x (auxSel k a).1 = decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = a.1) ∧
        c5.eval x (auxSel k a).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = a.1))) ∧
      (∀ k e, privActW k e < ctx.ℓ + 1 + c5.len) ∧
      (∀ x k e, c5.eval x (privActW k e) = ctx.privActive x k e) ∧
      (∀ k off, bundActW k off < ctx.ℓ + 1 + c5.len) ∧
      (∀ x k off, c5.eval x (bundActW k off) = ctx.bundleActive x k off) ∧
      (∀ k p', (pinW k p').1 < ctx.ℓ + 1 + c5.len ∧ (pinW k p').2 < ctx.ℓ + 1 + c5.len) ∧
      (∀ x k p',
        let target := if ctx.validBit x && (ctx.portRoute x k p').2.1 then (ctx.portRoute x k p').2.2.2.2 else false
        c5.eval x (pinW k p').1 = target ∧ c5.eval x (pinW k p').2 = !target) := by
  have h6 := ctx.six_lt_two_pow_w
  -- 1. isOrigV & vIsOrigV
  obtain ⟨c1, origSel, e1, l1, horigSel⟩ :=
    mk_fin_array (Δ := ctx.H * (4 * ctx.w + 8)) (α := Fin ctx.H → ℕ × ℕ) c0
      (P := fun c k f =>
        (∀ v, (f v).1 < ctx.ℓ + 1 + c.len ∧ (f v).2 < ctx.ℓ + 1 + c.len) ∧
        ∀ x v, c.eval x (f v).1 = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1) ∧
               c.eval x (f v).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1)))
      (fun k f he ⟨hb, ev⟩ =>
        ⟨fun v => ⟨lt_of_lt_of_le (hb v).1 (by have := he.le_len; omega), lt_of_lt_of_le (hb v).2 (by have := he.le_len; omega)⟩,
         fun x v => ⟨(he.eval_mono x _ (hb v).1).trans (ev x v).1, (he.eval_mono x _ (hb v).2).trans (ev x v).2⟩⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrV, eb, lb, harrV⟩ :=
          mk_fin_array (Δ := 4 * ctx.w + 8) (α := ℕ × ℕ) ca
            (P := fun c v res =>
              res.1 < ctx.ℓ + 1 + c.len ∧ res.2 < ctx.ℓ + 1 + c.len ∧
              ∀ x, c.eval x res.1 = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1) ∧
                   c.eval x res.2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1)))
            (fun v res he h =>
              ⟨lt_of_lt_of_le h.1 (by have := he.le_len; omega), lt_of_lt_of_le h.2.1 (by have := he.le_len; omega),
               fun x => ⟨(he.eval_mono x _ h.1).trans (h.2.2 x).1, (he.eval_mono x _ h.2.1).trans (h.2.2 x).2⟩⟩)
            (fun v c_i hei => by
              obtain ⟨c_a, w1, ea, la, hw1, ev1⟩ := mk_eqConst c_i (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 1 (by omega)
              obtain ⟨c_b, wV, eb1, lb1, hwV, evV⟩ := mk_eqConst c_a (ctx.pktWireVec k 3) (ctx.pktWireVec_lt _ _ _) v.1 (lt_trans v.2 ctx.hHw)
              have hw1_b : w1 < ctx.ℓ + 1 + c_b.len := lt_of_lt_of_le hw1 (by have := eb1.le_len; omega)
              obtain ⟨c_c, wOV, ec1, lc1, hwOV, evOV⟩ := mk_bin c_b (· && ·) w1 wV hw1_b hwV
              have hVal_c : wValid < ctx.ℓ + 1 + c_c.len :=
                lt_of_lt_of_le hVal (by have := ((hea.trans hei).trans ((ea.trans eb1).trans ec1)).le_len; omega)
              obtain ⟨c_d, wVOV, ed1, ld1, hwVOV, evVOV⟩ := mk_bin c_c (· && ·) wValid wOV hVal_c hwOV
              refine ⟨c_d, (wOV, wVOV), ((ea.trans eb1).trans ec1).trans ed1, by omega,
                lt_of_lt_of_le hwOV (by have := ed1.le_len; omega), hwVOV, fun x => ?_⟩
              have hov : c_c.eval x wOV = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1) := by
                rw [evOV, eb1.eval_mono x w1 hw1, ev1, evV, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
                by_cases h1 : ctx.pktVal x k 0 = 1 <;> by_cases h2 : ctx.pktVal x k 3 = v.1 <;> simp [h1, h2]
              refine ⟨(ed1.eval_mono x wOV hwOV).trans hov, ?_⟩
              rw [evVOV, ((hea.trans hei).trans ((ea.trans eb1).trans ec1)).eval_mono x wValid hVal, evVal x, hov])
        exact ⟨cb, arrV, eb, lb, fun v => ⟨(harrV v).1, (harrV v).2.1⟩, fun x v => (harrV v).2.2 x⟩)
  -- 2. isAuxA & vIsAuxA
  obtain ⟨c2, auxSel, e2, l2, hauxSel⟩ :=
    mk_fin_array (Δ := ctx.numAuxTypes * (4 * ctx.w + 8)) (α := Fin ctx.numAuxTypes → ℕ × ℕ) c1
      (P := fun c k f =>
        (∀ au, (f au).1 < ctx.ℓ + 1 + c.len ∧ (f au).2 < ctx.ℓ + 1 + c.len) ∧
        ∀ x au, c.eval x (f au).1 = decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1) ∧
                c.eval x (f au).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1)))
      (fun k f he ⟨hb, ev⟩ =>
        ⟨fun au => ⟨lt_of_lt_of_le (hb au).1 (by have := he.le_len; omega), lt_of_lt_of_le (hb au).2 (by have := he.le_len; omega)⟩,
         fun x au => ⟨(he.eval_mono x _ (hb au).1).trans (ev x au).1, (he.eval_mono x _ (hb au).2).trans (ev x au).2⟩⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrA, eb, lb, harrA⟩ :=
          mk_fin_array (Δ := 4 * ctx.w + 8) (α := ℕ × ℕ) ca
            (P := fun c au res =>
              res.1 < ctx.ℓ + 1 + c.len ∧ res.2 < ctx.ℓ + 1 + c.len ∧
              ∀ x, c.eval x res.1 = decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1) ∧
                   c.eval x res.2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1)))
            (fun au res he h =>
              ⟨lt_of_lt_of_le h.1 (by have := he.le_len; omega), lt_of_lt_of_le h.2.1 (by have := he.le_len; omega),
               fun x => ⟨(he.eval_mono x _ h.1).trans (h.2.2 x).1, (he.eval_mono x _ h.2.1).trans (h.2.2 x).2⟩⟩)
            (fun au c_i hei => by
              obtain ⟨c_a, w3, ea, la, hw3, ev3⟩ := mk_eqConst c_i (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 3 (by omega)
              obtain ⟨c_b, wA, eb1, lb1, hwA, evA⟩ := mk_eqConst c_a (ctx.pktWireVec k 3) (ctx.pktWireVec_lt _ _ _) au.1 (lt_trans au.2 ctx.hAuxNw)
              have hw3_b : w3 < ctx.ℓ + 1 + c_b.len := lt_of_lt_of_le hw3 (by have := eb1.le_len; omega)
              obtain ⟨c_c, wAA, ec1, lc1, hwAA, evAA⟩ := mk_bin c_b (· && ·) w3 wA hw3_b hwA
              have hVal_c : wValid < ctx.ℓ + 1 + c_c.len :=
                lt_of_lt_of_le hVal (by have := (((e1.trans hea).trans hei).trans ((ea.trans eb1).trans ec1)).le_len; omega)
              obtain ⟨c_d, wVAA, ed1, ld1, hwVAA, evVAA⟩ := mk_bin c_c (· && ·) wValid wAA hVal_c hwAA
              refine ⟨c_d, (wAA, wVAA), ((ea.trans eb1).trans ec1).trans ed1, by omega,
                lt_of_lt_of_le hwAA (by have := ed1.le_len; omega), hwVAA, fun x => ?_⟩
              have haa : c_c.eval x wAA = decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1) := by
                rw [evAA, eb1.eval_mono x w3 hw3, ev3, evA, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec]
                by_cases h1 : ctx.pktVal x k 0 = 3 <;> by_cases h2 : ctx.pktVal x k 3 = au.1 <;> simp [h1, h2]
              refine ⟨(ed1.eval_mono x wAA hwAA).trans haa, ?_⟩
              rw [evVAA, (((e1.trans hea).trans hei).trans ((ea.trans eb1).trans ec1)).eval_mono x wValid hVal, evVal x, haa])
        exact ⟨cb, arrA, eb, lb, fun au => ⟨(harrA au).1, (harrA au).2.1⟩, fun x au => (harrA au).2.2 x⟩)
  -- 3. privActW k e
  obtain ⟨c3, privActW, e3, l3, hprivActW⟩ :=
    mk_fin_array (Δ := ctx.M_E * (ctx.numAuxTypes + 3)) (α := Fin ctx.M_E → ℕ) c2
      (P := fun c k f =>
        (∀ e, f e < ctx.ℓ + 1 + c.len) ∧ ∀ x e, c.eval x (f e) = ctx.privActive x k e)
      (fun k f he ⟨hb, ev⟩ =>
        ⟨fun e => lt_of_lt_of_le (hb e) (by have := he.le_len; omega),
         fun x e => (he.eval_mono x _ (hb e)).trans (ev x e)⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrE, eb, lb, harrE⟩ :=
          mk_fin_array (Δ := ctx.numAuxTypes + 3) (α := ℕ) ca
            (P := fun c e w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w = ctx.privActive x k e)
            (fun e w he ⟨hw, ev⟩ =>
              ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x w hw).trans (ev x)⟩)
            (fun e c_i hei => by
              let auxTerms : Fin ctx.numAuxTypes → ℕ := fun au =>
                if e.1 < (ctx.auxNet au).numIntEdges then (auxSel k au).2 else ctx.ℓ
              have hauxTerms : ∀ au, auxTerms au < ctx.ℓ + 1 + c_i.len := fun au => by
                dsimp only [auxTerms]; split_ifs
                · exact lt_of_lt_of_le ((hauxSel k).1 au).2 (by have := (hea.trans hei).le_len; omega)
                · omega
              obtain ⟨c_a, wOrAux, ea, la, hwOrAux, evOrAux⟩ := mk_orFold c_i auxTerms hauxTerms
              let rootTerm : ℕ := if e.1 < ctx.nE_r then (origSel k ctx.v0).2 else ctx.ℓ
              have hrootTerm : rootTerm < ctx.ℓ + 1 + c_a.len := by
                dsimp only [rootTerm]; split_ifs
                · exact lt_of_lt_of_le ((horigSel k).1 ctx.v0).2 (by have := (((e2.trans hea).trans hei).trans ea).le_len; omega)
                · omega
              obtain ⟨c_b, wOut, eb1, lb1, hwOut, evOut⟩ := mk_bin c_a (· || ·) rootTerm wOrAux hrootTerm hwOrAux
              refine ⟨c_b, wOut, ea.trans eb1, by omega, hwOut, fun x => ?_⟩
              rw [evOut, evOrAux]
              have hr_val : c_a.eval x rootTerm =
                  (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = 0 ∧ e.1 < ctx.nE_r)) := by
                dsimp only [rootTerm]; by_cases he_r : e.1 < ctx.nE_r
                · rw [if_pos he_r, (((e2.trans hea).trans hei).trans ea).eval_mono x _ ((horigSel k).1 ctx.v0).2,
                      ((horigSel k).2 x ctx.v0).2]
                  cases ctx.validBit x <;> by_cases h1 : ctx.pktVal x k 0 = 1 <;> by_cases h0 : ctx.pktVal x k 3 = 0 <;> simp [h1, h0, he_r]
                · rw [if_neg he_r, ctx.eval_false c_a x]; simp [he_r]
              have ha_val : decide (∃ au : Fin ctx.numAuxTypes, c_i.eval x (auxTerms au) = true) =
                  (ctx.validBit x &&
                    if ctx.pktVal x k 0 = 3 then
                      if ha : ctx.pktVal x k 3 < ctx.numAuxTypes then decide (e.1 < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numIntEdges) else false
                    else false) := by
                have hterm : ∀ au : Fin ctx.numAuxTypes,
                    c_i.eval x (auxTerms au) =
                      (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = au.1 ∧ e.1 < (ctx.auxNet au).numIntEdges)) := by
                  intro au; dsimp only [auxTerms]; by_cases he_a : e.1 < (ctx.auxNet au).numIntEdges
                  · rw [if_pos he_a, (hea.trans hei).eval_mono x _ ((hauxSel k).1 au).2, ((hauxSel k).2 x au).2]
                    cases ctx.validBit x <;> by_cases h3 : ctx.pktVal x k 0 = 3 <;> by_cases h3a : ctx.pktVal x k 3 = au.1 <;> simp [h3, h3a, he_a]
                  · rw [if_neg he_a, ctx.eval_false c_i x]; simp [he_a]
                simp_rw [hterm]
                cases hvb : ctx.validBit x
                · simp
                · simp only [Bool.true_and, decide_eq_true_eq]
                  by_cases ht3 : ctx.pktVal x k 0 = 3
                  · rw [if_pos ht3]
                    by_cases ha : ctx.pktVal x k 3 < ctx.numAuxTypes
                    · rw [dif_pos ha]; refine decide_eq_decide.mpr ?_
                      constructor
                      · rintro ⟨au, _, h3a, hea'⟩; have : au = ⟨ctx.pktVal x k 3, ha⟩ := Fin.ext h3a.symm; rw [← this]; exact hea'
                      · intro hea'; exact ⟨⟨ctx.pktVal x k 3, ha⟩, ht3, rfl, hea'⟩
                    · rw [dif_neg ha]; exact decide_eq_false (by rintro ⟨au, _, h3a, _⟩; exact ha (h3a ▸ au.2))
                  · rw [if_neg ht3]; exact decide_eq_false (by rintro ⟨_, h3', _, _⟩; exact ht3 h3')
              rw [hr_val, ha_val]; unfold privActive
              cases ctx.validBit x
              · simp
              · simp only [Bool.true_and]
                by_cases ht1 : ctx.pktVal x k 0 = 1
                · simp [ht1]
                · simp [ht1])
        exact ⟨cb, arrE, eb, lb, fun e => (harrE e).1, fun x e => (harrE e).2 x⟩)
  -- 4. bundActW k off
  obtain ⟨c4, bundActW, e4, l4, hbundActW⟩ :=
    mk_fin_array (Δ := ctx.M_W * (6 * ctx.w + 8)) (α := Fin ctx.M_W → ℕ) c3
      (P := fun c k f =>
        (∀ off, f off < ctx.ℓ + 1 + c.len) ∧ ∀ x off, c.eval x (f off) = ctx.bundleActive x k off)
      (fun k f he ⟨hb, ev⟩ =>
        ⟨fun off => lt_of_lt_of_le (hb off) (by have := he.le_len; omega),
         fun x off => (he.eval_mono x _ (hb off)).trans (ev x off)⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrW, eb, lb, harrW⟩ :=
          mk_fin_array (Δ := 6 * ctx.w + 8) (α := ℕ) ca
            (P := fun c off w => w < ctx.ℓ + 1 + c.len ∧ ∀ x, c.eval x w = ctx.bundleActive x k off)
            (fun off w he ⟨hw, ev⟩ =>
              ⟨lt_of_lt_of_le hw (by have := he.le_len; omega), fun x => (he.eval_mono x w hw).trans (ev x)⟩)
            (fun off c_i hei => by
              let e0i := (((e1.trans e2).trans e3).trans hea).trans hei
              obtain ⟨c_a, w6, ea, la, hw6, ev6⟩ := mk_eqConst c_i (ctx.pktWireVec k 0) (ctx.pktWireVec_lt _ _ _) 6 h6
              have hTa : wTrue < ctx.ℓ + 1 + c_a.len := lt_of_lt_of_le hT (by have := (e0i.trans ea).le_len; omega)
              have evTa : ∀ x, c_a.eval x wTrue = true := fun x => ((e0i.trans ea).eval_mono x wTrue hT).trans (evT x)
              obtain ⟨c_b, wLt, eb1, lb1, hwLt, evLt⟩ :=
                mk_ltVec c_a (ctx.constVecW wTrue ctx.w off.1) (ctx.pktWireVec k 3) (ctx.constVecW_lt hTa _ _) (ctx.pktWireVec_lt _ _ _)
              have hw6_b : w6 < ctx.ℓ + 1 + c_b.len := lt_of_lt_of_le hw6 (by have := eb1.le_len; omega)
              obtain ⟨c_c, w6L, ec1, lc1, hw6L, ev6L⟩ := mk_bin c_b (· && ·) w6 wLt hw6_b hwLt
              have hVal_c : wValid < ctx.ℓ + 1 + c_c.len :=
                lt_of_lt_of_le hVal (by have := (e0i.trans ((ea.trans eb1).trans ec1)).le_len; omega)
              obtain ⟨c_d, wOut, ed1, ld1, hwOut, evOut⟩ := mk_bin c_c (· && ·) wValid w6L hVal_c hw6L
              refine ⟨c_d, wOut, ((ea.trans eb1).trans ec1).trans ed1, by omega, hwOut, fun x => ?_⟩
              rw [evOut, (e0i.trans ((ea.trans eb1).trans ec1)).eval_mono x wValid hVal, evVal x,
                  ev6L, eb1.eval_mono x w6 hw6, ev6, evLt, ctx.bitsToNat_pktWireVec, ctx.bitsToNat_pktWireVec,
                  ctx.bitsToNat_constVecW evTa x ctx.w off.1 (lt_trans off.2 ctx.hMWw)]
              unfold bundleActive
              cases ctx.validBit x <;> by_cases h1 : ctx.pktVal x k 0 = 6 <;> by_cases h2 : off.1 < ctx.pktVal x k 3 <;> simp [h1, h2])
        exact ⟨cb, arrW, eb, lb, fun off => (harrW off).1, fun x off => (harrW off).2 x⟩)
  -- 5. pinTarg k p' and pinTargNot k p'
  let e04 := ((e1.trans e2).trans e3).trans e4
  obtain ⟨c5, pinW, e5, l5, hpinW⟩ :=
    mk_fin_array (Δ := ctx.M_ext * 3) (α := Fin ctx.M_ext → ℕ × ℕ) c4
      (P := fun c k f =>
        (∀ p', (f p').1 < ctx.ℓ + 1 + c.len ∧ (f p').2 < ctx.ℓ + 1 + c.len) ∧
        ∀ x p',
          let target := if ctx.validBit x && (ctx.portRoute x k p').2.1 then (ctx.portRoute x k p').2.2.2.2 else false
          c.eval x (f p').1 = target ∧ c.eval x (f p').2 = !target)
      (fun k f he ⟨hb, ev⟩ =>
        ⟨fun p' => ⟨lt_of_lt_of_le (hb p').1 (by have := he.le_len; omega), lt_of_lt_of_le (hb p').2 (by have := he.le_len; omega)⟩,
         fun x p' => ⟨(he.eval_mono x _ (hb p').1).trans (ev x p').1, (he.eval_mono x _ (hb p').2).trans (ev x p').2⟩⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrP, eb, lb, harrP⟩ :=
          mk_fin_array (Δ := 3) (α := ℕ × ℕ) ca
            (P := fun c p' res =>
              res.1 < ctx.ℓ + 1 + c.len ∧ res.2 < ctx.ℓ + 1 + c.len ∧
              ∀ x,
                let target := if ctx.validBit x && (ctx.portRoute x k p').2.1 then (ctx.portRoute x k p').2.2.2.2 else false
                c.eval x res.1 = target ∧ c.eval x res.2 = !target)
            (fun p' res he ⟨h1, h2, ev⟩ =>
              ⟨lt_of_lt_of_le h1 (by have := he.le_len; omega), lt_of_lt_of_le h2 (by have := he.le_len; omega),
               fun x => ⟨(he.eval_mono x _ h1).trans (ev x).1, (he.eval_mono x _ h2).trans (ev x).2⟩⟩)
            (fun p' c_i hei => by
              let e0i := (e04.trans hea).trans hei
              have hVi : wValid < ctx.ℓ + 1 + c_i.len := lt_of_lt_of_le hVal (by have := e0i.le_len; omega)
              have hOi : rIsOut k p' < ctx.ℓ + 1 + c_i.len := lt_of_lt_of_le (hrO k p') (by have := e0i.le_len; omega)
              obtain ⟨c_a, wVO, ea, la, hwVO, evVO⟩ := mk_bin c_i (· && ·) wValid (rIsOut k p') hVi hOi
              have hZi : rZeta k p' < ctx.ℓ + 1 + c_a.len := lt_of_lt_of_le (hrZ k p') (by have := (e0i.trans ea).le_len; omega)
              obtain ⟨c_b, wTarg, eb1, lb1, hwTarg, evTarg⟩ := mk_bin c_a (· && ·) wVO (rZeta k p') hwVO hZi
              obtain ⟨c_c, wNot, ec1, lc1, hwNot, evNot⟩ := mk_not c_b wTarg hwTarg
              refine ⟨c_c, (wTarg, wNot), (ea.trans eb1).trans ec1, by omega,
                lt_of_lt_of_le hwTarg (by have := ec1.le_len; omega), hwNot, fun x => ?_⟩
              have ht : c_b.eval x wTarg =
                  (if ctx.validBit x && (ctx.portRoute x k p').2.1 then (ctx.portRoute x k p').2.2.2.2 else false) := by
                rw [evTarg, evVO, e0i.eval_mono x wValid hVal, evVal x, e0i.eval_mono x _ (hrO k p'), (evR x k p').1,
                    (e0i.trans ea).eval_mono x _ (hrZ k p'), (evR x k p').2]
                cases (ctx.validBit x && (ctx.portRoute x k p').2.1) <;> simp
              exact ⟨(ec1.eval_mono x wTarg hwTarg).trans ht, by rw [evNot, ht]⟩)
        exact ⟨cb, arrP, eb, lb, fun p' => ⟨(harrP p').1, (harrP p').2.1⟩, fun x p' => (harrP p').2.2 x⟩)
  let e15 := ((e2.trans e3).trans e4).trans e5
  let e25 := (e3.trans e4).trans e5
  let e35 := e4.trans e5
  refine ⟨c5, origSel, auxSel, privActW, bundActW, pinW, e04.trans e5, by omega,
    fun k v => ⟨lt_of_lt_of_le ((horigSel k).1 v).1 (by have := e15.le_len; omega),
                lt_of_lt_of_le ((horigSel k).1 v).2 (by have := e15.le_len; omega)⟩,
    fun x k v => ⟨(e15.eval_mono x _ ((horigSel k).1 v).1).trans ((horigSel k).2 x v).1,
                  (e15.eval_mono x _ ((horigSel k).1 v).2).trans ((horigSel k).2 x v).2⟩,
    fun k a => ⟨lt_of_lt_of_le ((hauxSel k).1 a).1 (by have := e25.le_len; omega),
                lt_of_lt_of_le ((hauxSel k).1 a).2 (by have := e25.le_len; omega)⟩,
    fun x k a => ⟨(e25.eval_mono x _ ((hauxSel k).1 a).1).trans ((hauxSel k).2 x a).1,
                  (e25.eval_mono x _ ((hauxSel k).1 a).2).trans ((hauxSel k).2 x a).2⟩,
    fun k e => lt_of_lt_of_le ((hprivActW k).1 e) (by have := e35.le_len; omega),
    fun x k e => (e35.eval_mono x _ ((hprivActW k).1 e)).trans ((hprivActW k).2 x e),
    fun k off => lt_of_lt_of_le ((hbundActW k).1 off) (by have := e5.le_len; omega),
    fun x k off => (e5.eval_mono x _ ((hbundActW k).1 off)).trans ((hbundActW k).2 x off),
    fun k p' => (hpinW k).1 p',
    fun x k p' => (hpinW k).2 x p'⟩

/-- Step 4.6b: Build Range-1 `r1Edge k i q : Fin eBits → ℕ`. -/
private lemma build_r1Edge (c5 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT5 : wTrue < ctx.ℓ + 1 + c5.len) (evT5 : ∀ x, c5.eval x wTrue = true)
    (rEdge : Fin ctx.N_pkt → Fin ctx.M_ext → Fin ctx.eBits → ℕ)
    (hrE : ∀ k p' b, rEdge k p' b < ctx.ℓ + 1 + c5.len)
    (evRE : ∀ x k p', ctx.validBit x = true →
      bitsToNat (fun b : Fin ctx.eBits => c5.eval x (rEdge k p' b)) = (ctx.portRoute x k p').2.2.2.1)
    (origSel : Fin ctx.N_pkt → Fin ctx.H → ℕ × ℕ)
    (auxSel : Fin ctx.N_pkt → Fin ctx.numAuxTypes → ℕ × ℕ)
    (horigSel : ∀ k v, (origSel k v).1 < ctx.ℓ + 1 + c5.len)
    (evOrigSel : ∀ x k v, c5.eval x (origSel k v).1 = decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1))
    (hauxSel : ∀ k a, (auxSel k a).1 < ctx.ℓ + 1 + c5.len)
    (evAuxSel : ∀ x k a, c5.eval x (auxSel k a).1 = decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = a.1)) :
    ∃ (c6 : BCirc ctx.ℓ) (r1Edge : Fin ctx.N_pkt → Fin ctx.M_V → Fin 3 → Fin ctx.eBits → ℕ),
      c5.Ext c6 ∧
      c6.len ≤ c5.len + ctx.N_pkt * (ctx.M_V * (3 * ((ctx.H + ctx.numAuxTypes) * (3 * ctx.eBits)))) ∧
      (∀ k i q b, r1Edge k i q b < ctx.ℓ + 1 + c6.len) ∧
      ∀ x k i (q : Fin 3) (hq : q.1 < ctx.memVertDeg x k i.1),
        bitsToNat (fun b : Fin ctx.eBits => c6.eval x (r1Edge k i q b)) = (ctx.memVertWire x k i.1 ⟨q.1, hq⟩).1 := by
  let M_sel := ctx.H + ctx.numAuxTypes
  obtain ⟨c6, r1Edge, e6, l6, hr1Edge⟩ :=
    mk_fin_array (m := ctx.N_pkt) (Δ := ctx.M_V * (3 * (M_sel * (3 * ctx.eBits))))
      (α := Fin ctx.M_V → Fin 3 → Fin ctx.eBits → ℕ) c5
      (P := fun c (k : Fin ctx.N_pkt) f =>
        (∀ (i : Fin ctx.M_V) (q : Fin 3) (b : Fin ctx.eBits), f i q b < ctx.ℓ + 1 + c.len) ∧
        ∀ (x : Fin ctx.ℓ → Bool) (i : Fin ctx.M_V) (q : Fin 3) (hq : q.1 < ctx.memVertDeg x k i.1),
          bitsToNat (fun b : Fin ctx.eBits => c.eval x (f i q b)) = (ctx.memVertWire x k i.1 ⟨q.1, hq⟩).1)
      (fun k f he h =>
        ⟨fun i q b => lt_of_lt_of_le (h.1 i q b) (by have := he.le_len; omega),
         fun x i q hq => by
           rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 i q b)]
           exact h.2 x i q hq⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrI, eb, lb, harrI⟩ :=
          mk_fin_array (m := ctx.M_V) (Δ := 3 * (M_sel * (3 * ctx.eBits))) (α := Fin 3 → Fin ctx.eBits → ℕ) ca
            (P := fun c (i : Fin ctx.M_V) g =>
              (∀ (q : Fin 3) (b : Fin ctx.eBits), g q b < ctx.ℓ + 1 + c.len) ∧
              ∀ (x : Fin ctx.ℓ → Bool) (q : Fin 3) (hq : q.1 < ctx.memVertDeg x k i.1),
                bitsToNat (fun b : Fin ctx.eBits => c.eval x (g q b)) = (ctx.memVertWire x k i.1 ⟨q.1, hq⟩).1)
            (fun i g he h =>
              ⟨fun q b => lt_of_lt_of_le (h.1 q b) (by have := he.le_len; omega),
               fun x q hq => by
                 rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 q b)]
                 exact h.2 x q hq⟩)
            (fun i c_i hei => by
              obtain ⟨c_o, arrQ, eo, lo, harrQ⟩ :=
                mk_fin_array (m := 3) (Δ := M_sel * (3 * ctx.eBits)) (α := Fin ctx.eBits → ℕ) c_i
                  (P := fun c (q : Fin 3) ws =>
                    (∀ b : Fin ctx.eBits, ws b < ctx.ℓ + 1 + c.len) ∧
                    ∀ (x : Fin ctx.ℓ → Bool) (hq : q.1 < ctx.memVertDeg x k i.1),
                      bitsToNat (fun b : Fin ctx.eBits => c.eval x (ws b)) = (ctx.memVertWire x k i.1 ⟨q.1, hq⟩).1)
                  (fun q ws he h =>
                    ⟨fun b => lt_of_lt_of_le (h.1 b) (by have := he.le_len; omega),
                     fun x hq => by
                       rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 b)]
                       exact h.2 x hq⟩)
                  (fun q c_j hej => by
                    let e5j := (hea.trans hei).trans hej
                    have hTj : wTrue < ctx.ℓ + 1 + c_j.len := lt_of_lt_of_le hT5 (by have := e5j.le_len; omega)
                    have evTj : ∀ x, c_j.eval x wTrue = true := fun x => (e5j.eval_mono x wTrue hT5).trans (evT5 x)
                    let cond : Fin M_sel → ℕ := fun s =>
                      if hs : s.1 < ctx.H then (origSel k ⟨s.1, hs⟩).1
                      else (auxSel k ⟨s.1 - ctx.H, by omega⟩).1
                    let vals : Fin M_sel → Fin ctx.eBits → ℕ := fun s =>
                      if hs : s.1 < ctx.H then
                        if hv0 : s.1 = 0 then
                          if hi : i.1 < ctx.nV_r then
                            if hq : q.1 < ctx.deg_r ⟨i.1, hi⟩ then
                              match ctx.wire_r ⟨i.1, hi⟩ ⟨q.1, hq⟩ with
                              | Sum.inl e => ctx.constVecW wTrue ctx.eBits (ctx.ePriv k ⟨e.1, lt_of_lt_of_le e.2 (le_max_left _ _)⟩).1
                              | Sum.inr p' => rEdge k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le ctx.v0)) (le_max_left _ _)⟩
                            else fun _ => ctx.ℓ
                          else fun _ => ctx.ℓ
                        else
                          let net := ctx.nonRootNet ⟨s.1, hs⟩ hv0
                          if hi : i.1 < net.numVerts then
                            if hq : q.1 < net.deg ⟨i.1, hi⟩ then
                              match net.wire ⟨i.1, hi⟩ ⟨q.1, hq⟩ with
                              | Sum.inl _ => fun _ => ctx.ℓ
                              | Sum.inr p' => rEdge k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hdeg_le _)) (le_max_left _ _)⟩
                            else fun _ => ctx.ℓ
                          else fun _ => ctx.ℓ
                      else
                        let au : Fin ctx.numAuxTypes := ⟨s.1 - ctx.H, by omega⟩
                        let net := ctx.auxNet au
                        if hi : i.1 < net.numVerts then
                          if hq : q.1 < net.deg ⟨i.1, hi⟩ then
                            match net.wire ⟨i.1, hi⟩ ⟨q.1, hq⟩ with
                            | Sum.inl e => ctx.constVecW wTrue ctx.eBits (ctx.ePriv k ⟨e.1, lt_of_lt_of_le (lt_of_lt_of_le e.2 (ctx.hAux_spec _).2.2.2.1) (le_max_right _ _)⟩).1
                            | Sum.inr p' => rEdge k ⟨p'.1, lt_of_lt_of_le (lt_of_lt_of_le p'.2 (ctx.hAux_spec _).2.2.2.2) (le_max_right _ _)⟩
                          else fun _ => ctx.ℓ
                        else fun _ => ctx.ℓ
                    have hcond : ∀ s, cond s < ctx.ℓ + 1 + c_j.len := fun s => by
                      dsimp only [cond]; split_ifs with hs
                      · exact lt_of_lt_of_le (horigSel k ⟨s.1, hs⟩) (by have := e5j.le_len; omega)
                      · exact lt_of_lt_of_le (hauxSel k ⟨s.1 - ctx.H, by omega⟩) (by have := e5j.le_len; omega)
                    have hvals : ∀ s b, vals s b < ctx.ℓ + 1 + c_j.len := fun s b => by
                      dsimp only [vals]
                      by_cases hs : s.1 < ctx.H
                      · rw [dif_pos hs]
                        by_cases hv0 : s.1 = 0
                        · rw [dif_pos hv0]
                          by_cases hi : i.1 < ctx.nV_r
                          · rw [dif_pos hi]
                            by_cases hq' : q.1 < ctx.deg_r ⟨i.1, hi⟩
                            · rw [dif_pos hq']
                              cases ctx.wire_r ⟨i.1, hi⟩ ⟨q.1, hq'⟩ with
                              | inl e => exact ctx.constVecW_lt hTj _ _ _
                              | inr p' => exact lt_of_lt_of_le (hrE k _ b) (by have := e5j.le_len; omega)
                            · rw [dif_neg hq']; omega
                          · rw [dif_neg hi]; omega
                        · rw [dif_neg hv0]
                          by_cases hi : i.1 < (ctx.nonRootNet ⟨s.1, hs⟩ hv0).numVerts
                          · rw [dif_pos hi]
                            by_cases hq' : q.1 < (ctx.nonRootNet ⟨s.1, hs⟩ hv0).deg ⟨i.1, hi⟩
                            · rw [dif_pos hq']
                              cases (ctx.nonRootNet ⟨s.1, hs⟩ hv0).wire ⟨i.1, hi⟩ ⟨q.1, hq'⟩ with
                              | inl _ => dsimp only; omega
                              | inr p' => exact lt_of_lt_of_le (hrE k _ b) (by have := e5j.le_len; omega)
                            · rw [dif_neg hq']; omega
                          · rw [dif_neg hi]; omega
                      · rw [dif_neg hs]
                        by_cases hi : i.1 < (ctx.auxNet ⟨s.1 - ctx.H, by omega⟩).numVerts
                        · rw [dif_pos hi]
                          by_cases hq' : q.1 < (ctx.auxNet ⟨s.1 - ctx.H, by omega⟩).deg ⟨i.1, hi⟩
                          · rw [dif_pos hq']
                            cases (ctx.auxNet ⟨s.1 - ctx.H, by omega⟩).wire ⟨i.1, hi⟩ ⟨q.1, hq'⟩ with
                            | inl e => exact ctx.constVecW_lt hTj _ _ _
                            | inr p' => exact lt_of_lt_of_le (hrE k _ b) (by have := e5j.le_len; omega)
                          · rw [dif_neg hq']; omega
                        · rw [dif_neg hi]; omega
                    obtain ⟨c_z, outW, ez, lz, houtW, evOut⟩ := mk_selectVec c_j cond hcond vals hvals (fun _ => ctx.ℓ) (fun _ => by omega)
                    refine ⟨c_z, outW, ez, lz, houtW, fun x hq => ?_⟩
                    have hcond_v : ∀ s : Fin M_sel, c_j.eval x (cond s) =
                        if s.1 < ctx.H then decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = s.1)
                        else decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = s.1 - ctx.H) := by
                      intro s; dsimp only [cond]; split_ifs with hs
                      · rw [e5j.eval_mono x _ (horigSel k ⟨s.1, hs⟩)]
                        exact evOrigSel x k ⟨s.1, hs⟩
                      · rw [e5j.eval_mono x _ (hauxSel k ⟨s.1 - ctx.H, by omega⟩)]
                        exact evAuxSel x k ⟨s.1 - ctx.H, by omega⟩
                    have hcases := ctx.memVertWire_cases x k i.1 ⟨q.1, hq⟩
                    have hval : ctx.validBit x = true := hcases.1
                    rcases hcases.2 with ⟨ht1, hv, hv0, hi, hqr, hmatch⟩ | ⟨ht1, hv, hv0, hi, hqn, p', hnw, hmw, _⟩ | ⟨ht3, ha, hi, hqa, hmatch⟩
                    · let s0 : Fin M_sel := ⟨0, by dsimp [M_sel]; omega⟩
                      have h0H : 0 < ctx.H := by have := ctx.hH_pos; omega
                      have hs0_t : c_j.eval x (cond s0) = true := by
                        rw [hcond_v s0]; dsimp only [s0]; rw [if_pos h0H, decide_eq_true_eq]; exact ⟨ht1, hv0⟩
                      have hs0_u : ∀ s : Fin M_sel, s ≠ s0 → c_j.eval x (cond s) = false := fun s hne => by
                        rw [hcond_v s]; split_ifs with hs
                        · exact decide_eq_false (fun h => hne (Fin.ext (by dsimp [s0]; omega)))
                        · exact decide_eq_false (fun h => by omega)
                      have hev_f : (fun b : Fin ctx.eBits => c_z.eval x (outW b)) = fun b => c_j.eval x (vals s0 b) := by
                        funext b; rw [evOut x b]
                        exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).1 s0 hs0_t hs0_u
                      rw [hev_f]
                      dsimp only [vals, s0]
                      rw [dif_pos h0H, dif_pos rfl, dif_pos hi, dif_pos hqr]
                      cases hwr : ctx.wire_r ⟨i.1, hi⟩ ⟨q.1, hqr⟩ with
                      | inl e =>
                        rw [hwr] at hmatch; rw [hmatch]
                        exact ctx.bitsToNat_constVecW evTj x ctx.eBits _ (lt_trans (ctx.ePriv k _).2 ctx.E_tot_lt_pow_eBits)
                      | inr p' =>
                        rw [hwr] at hmatch; rw [hmatch.1]
                        rw [show (fun b => c_j.eval x (rEdge k _ b)) = fun b => c5.eval x (rEdge k _ b) from funext fun b => e5j.eval_mono x _ (hrE k _ b)]
                        exact evRE x k _ hval
                    · let s0 : Fin M_sel := ⟨ctx.pktVal x k 3, by dsimp [M_sel]; omega⟩
                      have hs0_t : c_j.eval x (cond s0) = true := by
                        rw [hcond_v s0, if_pos hv, decide_eq_true_eq]; exact ⟨ht1, rfl⟩
                      have hs0_u : ∀ s : Fin M_sel, s ≠ s0 → c_j.eval x (cond s) = false := fun s hne => by
                        rw [hcond_v s]; split_ifs with hs
                        · exact decide_eq_false (fun h => hne (Fin.ext (by dsimp [s0]; omega)))
                        · exact decide_eq_false (fun h => by omega)
                      have hev_f : (fun b : Fin ctx.eBits => c_z.eval x (outW b)) = fun b => c_j.eval x (vals s0 b) := by
                        funext b; rw [evOut x b]
                        exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).1 s0 hs0_t hs0_u
                      rw [hev_f]
                      dsimp only [vals, s0]
                      rw [dif_pos hv, dif_neg hv0, dif_pos hi, dif_pos hqn, hnw, hmw]
                      rw [show (fun b => c_j.eval x (rEdge k _ b)) = fun b => c5.eval x (rEdge k _ b) from funext fun b => e5j.eval_mono x _ (hrE k _ b)]
                      exact evRE x k _ hval
                    · let s0 : Fin M_sel := ⟨ctx.H + ctx.pktVal x k 3, by dsimp [M_sel]; omega⟩
                      have hs0_nH : ¬ s0.1 < ctx.H := by dsimp [s0]; omega
                      have hs0_sub : (⟨s0.1 - ctx.H, by dsimp [s0]; omega⟩ : Fin ctx.numAuxTypes) = ⟨ctx.pktVal x k 3, ha⟩ := Fin.ext (by dsimp [s0]; omega)
                      have hs0_t : c_j.eval x (cond s0) = true := by
                        rw [hcond_v s0, if_neg hs0_nH, decide_eq_true_eq]; exact ⟨ht3, by dsimp [s0]; omega⟩
                      have hs0_u : ∀ s : Fin M_sel, s ≠ s0 → c_j.eval x (cond s) = false := fun s hne => by
                        rw [hcond_v s]; split_ifs with hs
                        · exact decide_eq_false (fun h => by omega)
                        · exact decide_eq_false (fun h => hne (Fin.ext (by dsimp [s0]; omega)))
                      have hev_f : (fun b : Fin ctx.eBits => c_z.eval x (outW b)) = fun b => c_j.eval x (vals s0 b) := by
                        funext b; rw [evOut x b]
                        exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).1 s0 hs0_t hs0_u
                      rw [hev_f]
                      dsimp only [vals]
                      rw [dif_neg hs0_nH]
                      generalize h_au : (⟨s0.1 - ctx.H, by dsimp [s0]; omega⟩ : Fin ctx.numAuxTypes) = au
                      have hau_eq : au = ⟨ctx.pktVal x k 3, ha⟩ := by rw [← h_au]; exact hs0_sub
                      subst hau_eq
                      rw [dif_pos hi, dif_pos hqa]
                      cases hwa : (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).wire ⟨i.1, hi⟩ ⟨q.1, hqa⟩ with
                      | inl e =>
                        rw [hwa] at hmatch; rw [hmatch]
                        exact ctx.bitsToNat_constVecW evTj x ctx.eBits _ (lt_trans (ctx.ePriv k _).2 ctx.E_tot_lt_pow_eBits)
                      | inr p' =>
                        rw [hwa] at hmatch; rw [hmatch.1]
                        rw [show (fun b => c_j.eval x (rEdge k _ b)) = fun b => c5.eval x (rEdge k _ b) from funext fun b => e5j.eval_mono x _ (hrE k _ b)]
                        exact evRE x k _ hval)
              exact ⟨c_o, arrQ, eo, by omega, fun q => (harrQ q).1, fun x q => (harrQ q).2 x⟩)
        exact ⟨cb, arrI, eb, lb, fun i => (harrI i).1, fun x i => (harrI i).2 x⟩)
  exact ⟨c6, r1Edge, e6, l6, fun k => (hr1Edge k).1, fun x k => (hr1Edge k).2 x⟩

/-- Step 4.6c: Build Range-1 `r1Tab k i idx : Fin pBits → ℕ`. -/
private lemma build_r1Tab (c6 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT6 : wTrue < ctx.ℓ + 1 + c6.len) (evT6 : ∀ x, c6.eval x wTrue = true)
    (rootTabW : Fin ctx.N_pkt → Fin ctx.nV_r → Fin 8 → ℕ)
    (hRT : ∀ k i idx, rootTabW k i idx < ctx.ℓ + 1 + c6.len)
    (evRT : ∀ x k i idx,
      (if c6.eval x (rootTabW k i idx) then (1 : ZMod p) else 0) =
        ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩))
    (origSel : Fin ctx.N_pkt → Fin ctx.H → ℕ × ℕ)
    (auxSel : Fin ctx.N_pkt → Fin ctx.numAuxTypes → ℕ × ℕ)
    (horigSel : ∀ k v, (origSel k v).2 < ctx.ℓ + 1 + c6.len)
    (evOrigSel : ∀ x k v,
      c6.eval x (origSel k v).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = v.1)))
    (hauxSel : ∀ k a, (auxSel k a).2 < ctx.ℓ + 1 + c6.len)
    (evAuxSel : ∀ x k a,
      c6.eval x (auxSel k a).2 = (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = a.1))) :
    ∃ (c7 : BCirc ctx.ℓ) (r1Tab : Fin ctx.N_pkt → Fin ctx.M_V → Fin 8 → Fin ctx.pBits → ℕ),
      c6.Ext c7 ∧
      c7.len ≤ c6.len + ctx.N_pkt * (ctx.M_V * (8 * ((ctx.H + ctx.numAuxTypes) * (3 * ctx.pBits)))) ∧
      (∀ k i idx b, r1Tab k i idx b < ctx.ℓ + 1 + c7.len) ∧
      ∀ x k i idx,
        (bitsToNat (fun b : Fin ctx.pBits => c7.eval x (r1Tab k i idx b)) : ZMod p) =
          ctx.memVertTable x k i.1 (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.memVertDeg_le_three x k i.1)⟩) := by
  have hK := ctx.K_sz_bounds
  have hp_lt : p < 2 ^ ctx.pBits := by
    dsimp only [pBits]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) p
  have h1_lt_p : 1 < 2 ^ ctx.pBits := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
    omega
  let M_sel := ctx.H + ctx.numAuxTypes
  obtain ⟨c7, r1Tab, e7, l7, hr1Tab⟩ :=
    mk_fin_array (m := ctx.N_pkt) (Δ := ctx.M_V * (8 * (M_sel * (3 * ctx.pBits))))
      (α := Fin ctx.M_V → Fin 8 → Fin ctx.pBits → ℕ) c6
      (P := fun c k f =>
        (∀ i idx b, f i idx b < ctx.ℓ + 1 + c.len) ∧
        ∀ x i idx,
          (bitsToNat (fun b : Fin ctx.pBits => c.eval x (f i idx b)) : ZMod p) =
            ctx.memVertTable x k i.1 (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.memVertDeg_le_three x k i.1)⟩))
      (fun k f he h =>
        ⟨fun i idx b => lt_of_lt_of_le (h.1 i idx b) (by have := he.le_len; omega),
         fun x i idx => by
           rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 i idx b)]
           exact h.2 x i idx⟩)
      (fun k ca hea => by
        obtain ⟨cb, arrI, eb, lb, harrI⟩ :=
          mk_fin_array (m := ctx.M_V) (Δ := 8 * (M_sel * (3 * ctx.pBits))) (α := Fin 8 → Fin ctx.pBits → ℕ) ca
            (P := fun c i g =>
              (∀ idx b, g idx b < ctx.ℓ + 1 + c.len) ∧
              ∀ x idx,
                (bitsToNat (fun b : Fin ctx.pBits => c.eval x (g idx b)) : ZMod p) =
                  ctx.memVertTable x k i.1 (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.memVertDeg_le_three x k i.1)⟩))
            (fun i g he h =>
              ⟨fun idx b => lt_of_lt_of_le (h.1 idx b) (by have := he.le_len; omega),
               fun x idx => by
                 rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 idx b)]
                 exact h.2 x idx⟩)
            (fun i c_i hei => by
              obtain ⟨c_o, arrA, eo, lo, harrA⟩ :=
                mk_fin_array (m := 8) (Δ := M_sel * (3 * ctx.pBits)) (α := Fin ctx.pBits → ℕ) c_i
                  (P := fun c idx ws =>
                    (∀ b, ws b < ctx.ℓ + 1 + c.len) ∧
                    ∀ x, (bitsToNat (fun b : Fin ctx.pBits => c.eval x (ws b)) : ZMod p) =
                      ctx.memVertTable x k i.1 (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.memVertDeg_le_three x k i.1)⟩))
                  (fun idx ws he h =>
                    ⟨fun b => lt_of_lt_of_le (h.1 b) (by have := he.le_len; omega),
                     fun x => by
                       rw [show (fun b => _) = fun b => _ from funext fun b => he.eval_mono x _ (h.1 b)]
                       exact h.2 x⟩)
                  (fun idx c_j hej => by
                    let e6j := (hea.trans hei).trans hej
                    have hTj : wTrue < ctx.ℓ + 1 + c_j.len := lt_of_lt_of_le hT6 (by have := e6j.le_len; omega)
                    have evTj : ∀ x, c_j.eval x wTrue = true := fun x => (e6j.eval_mono x wTrue hT6).trans (evT6 x)
                    let cond : Fin M_sel → ℕ := fun s =>
                      if hs : s.1 < ctx.H then (origSel k ⟨s.1, hs⟩).2
                      else (auxSel k ⟨s.1 - ctx.H, by omega⟩).2
                    let oneW : Fin ctx.pBits → ℕ := ctx.constVecW wTrue ctx.pBits 1
                    let vals : Fin M_sel → Fin ctx.pBits → ℕ := fun s =>
                      if hs : s.1 < ctx.H then
                        if hv0 : s.1 = 0 then
                          if hi : i.1 < ctx.nV_r then
                            fun b => if b.1 = 0 then rootTabW k ⟨i.1, hi⟩ idx else ctx.ℓ
                          else oneW
                        else
                          let net := ctx.nonRootNet ⟨s.1, hs⟩ hv0
                          if hi : i.1 < net.numVerts then
                            ctx.constVecW wTrue ctx.pBits
                              (net.table ⟨i.1, hi⟩ (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 ((ctx.hNR_spec _ hv0).1 ⟨i.1, hi⟩)⟩)).val
                          else oneW
                      else
                        let au : Fin ctx.numAuxTypes := ⟨s.1 - ctx.H, by omega⟩
                        let net := ctx.auxNet au
                        if hi : i.1 < net.numVerts then
                          ctx.constVecW wTrue ctx.pBits
                            (net.table ⟨i.1, hi⟩ (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 ((ctx.hAux_spec au).1 ⟨i.1, hi⟩)⟩)).val
                        else oneW
                    have hcond : ∀ s, cond s < ctx.ℓ + 1 + c_j.len := fun s => by
                      dsimp only [cond]; split_ifs with hs
                      · exact lt_of_lt_of_le (horigSel k ⟨s.1, hs⟩) (by have := e6j.le_len; omega)
                      · exact lt_of_lt_of_le (hauxSel k ⟨s.1 - ctx.H, by omega⟩) (by have := e6j.le_len; omega)
                    have hvals : ∀ s b, vals s b < ctx.ℓ + 1 + c_j.len := fun s b => by
                      dsimp only [vals, oneW]
                      by_cases hs : s.1 < ctx.H
                      · rw [dif_pos hs]
                        by_cases hv0 : s.1 = 0
                        · rw [dif_pos hv0]
                          by_cases hi : i.1 < ctx.nV_r
                          · rw [dif_pos hi]; split_ifs
                            · exact lt_of_lt_of_le (hRT k ⟨i.1, hi⟩ idx) (by have := e6j.le_len; omega)
                            · omega
                          · rw [dif_neg hi]; exact ctx.constVecW_lt hTj _ _ _
                        · rw [dif_neg hv0]
                          by_cases hi : i.1 < (ctx.nonRootNet ⟨s.1, hs⟩ hv0).numVerts
                          · rw [dif_pos hi]; exact ctx.constVecW_lt hTj _ _ _
                          · rw [dif_neg hi]; exact ctx.constVecW_lt hTj _ _ _
                      · rw [dif_neg hs]
                        by_cases hi : i.1 < (ctx.auxNet ⟨s.1 - ctx.H, by omega⟩).numVerts
                        · rw [dif_pos hi]; exact ctx.constVecW_lt hTj _ _ _
                        · rw [dif_neg hi]; exact ctx.constVecW_lt hTj _ _ _
                    obtain ⟨c_z, outW, ez, lz, houtW, evOut⟩ :=
                      mk_selectVec c_j cond hcond vals hvals oneW (ctx.constVecW_lt hTj _ _)
                    refine ⟨c_z, outW, ez, lz, houtW, fun x => ?_⟩
                    have hcond_v : ∀ s : Fin M_sel, c_j.eval x (cond s) =
                        if s.1 < ctx.H then (ctx.validBit x && decide (ctx.pktVal x k 0 = 1 ∧ ctx.pktVal x k 3 = s.1))
                        else (ctx.validBit x && decide (ctx.pktVal x k 0 = 3 ∧ ctx.pktVal x k 3 = s.1 - ctx.H)) := by
                      intro s; dsimp only [cond]; split_ifs with hs
                      · rw [e6j.eval_mono x _ (horigSel k ⟨s.1, hs⟩)]
                        exact evOrigSel x k ⟨s.1, hs⟩
                      · rw [e6j.eval_mono x _ (hauxSel k ⟨s.1 - ctx.H, by omega⟩)]
                        exact evAuxSel x k ⟨s.1 - ctx.H, by omega⟩
                    have hbit0_eq : ∀ w : ℕ, w < ctx.ℓ + 1 + c_j.len →
                        (bitsToNat (fun b : Fin ctx.pBits => c_j.eval x (if b.1 = 0 then w else ctx.ℓ)) : ZMod p) =
                          if c_j.eval x w then (1 : ZMod p) else 0 := by
                      intro w _
                      have hsum : bitsToNat (fun b : Fin ctx.pBits => c_j.eval x (if b.1 = 0 then w else ctx.ℓ)) =
                          if c_j.eval x w then 1 else 0 := by
                        unfold bitsToNat
                        rw [Finset.sum_eq_single (⟨0, hK.2.2.2.1⟩ : Fin ctx.pBits)]
                        · simp
                        · intro b _ hne
                          have hne0 : b.1 ≠ 0 := fun h => hne (Fin.ext h)
                          simp [hne0, ctx.eval_false c_j x]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      rw [hsum]; cases c_j.eval x w <;> simp
                    have hone_eq : (bitsToNat (fun b : Fin ctx.pBits => c_j.eval x (oneW b)) : ZMod p) = 1 := by
                      dsimp only [oneW]; rw [ctx.bitsToNat_constVecW evTj x ctx.pBits 1 h1_lt_p]; simp
                    unfold memVertTable
                    by_cases hval : ctx.validBit x = true
                    · rw [dif_pos hval]
                      by_cases ht1 : ctx.pktVal x k 0 = 1
                      · rw [dif_pos ht1]
                        by_cases hv : ctx.pktVal x k 3 < ctx.H
                        · rw [dif_pos hv]
                          let s0 : Fin M_sel := ⟨ctx.pktVal x k 3, by dsimp [M_sel]; omega⟩
                          have hs0_t : c_j.eval x (cond s0) = true := by
                            rw [hcond_v s0, if_pos hv, hval, Bool.true_and, decide_eq_true_eq]; exact ⟨ht1, rfl⟩
                          have hs0_u : ∀ s : Fin M_sel, s ≠ s0 → c_j.eval x (cond s) = false := fun s hne => by
                            rw [hcond_v s, hval, Bool.true_and]; split_ifs with hs
                            · exact decide_eq_false (fun h => hne (Fin.ext (by dsimp [s0]; omega)))
                            · exact decide_eq_false (fun h => by omega)
                          have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (vals s0 b) := by
                            funext b; rw [evOut x b]
                            exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).1 s0 hs0_t hs0_u
                          rw [hev_f]; dsimp only [vals, s0]; rw [dif_pos hv]
                          by_cases hv0 : ctx.pktVal x k 3 = 0
                          · rw [dif_pos hv0, dif_pos hv0]
                            by_cases hi : i.1 < ctx.nV_r
                            · rw [dif_pos hi, dif_pos hi, hbit0_eq _ (lt_of_lt_of_le (hRT k ⟨i.1, hi⟩ idx) (by have := e6j.le_len; omega)),
                                  e6j.eval_mono x _ (hRT k ⟨i.1, hi⟩ idx), evRT x k ⟨i.1, hi⟩ idx]
                            · rw [dif_neg hi, dif_neg hi]; exact hone_eq
                          · rw [dif_neg hv0, dif_neg hv0]
                            by_cases hi : i.1 < (ctx.nonRootNet ⟨ctx.pktVal x k 3, hv⟩ hv0).numVerts
                            · rw [dif_pos hi, dif_pos hi, ctx.bitsToNat_constVecW evTj x ctx.pBits _ (lt_trans (ZMod.val_lt _) hp_lt), ZMod.natCast_zmod_val]
                            · rw [dif_neg hi, dif_neg hi]; exact hone_eq
                        · rw [dif_neg hv]
                          have hallF : ∀ s : Fin M_sel, c_j.eval x (cond s) = false := fun s => by
                            rw [hcond_v s, hval, Bool.true_and]; split_ifs with hs
                            · exact decide_eq_false (fun h => hv (h.2 ▸ hs))
                            · exact decide_eq_false (fun h => by omega)
                          have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (oneW b) := by
                            funext b; rw [evOut x b]
                            exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).2 hallF
                          rw [hev_f]; exact hone_eq
                      · rw [dif_neg ht1]
                        by_cases ht3 : ctx.pktVal x k 0 = 3
                        · rw [dif_pos ht3]
                          by_cases ha : ctx.pktVal x k 3 < ctx.numAuxTypes
                          · rw [dif_pos ha]
                            let s0 : Fin M_sel := ⟨ctx.H + ctx.pktVal x k 3, by dsimp [M_sel]; omega⟩
                            have hs0_nH : ¬ s0.1 < ctx.H := by dsimp [s0]; omega
                            have hs0_sub : (⟨s0.1 - ctx.H, by dsimp [s0]; omega⟩ : Fin ctx.numAuxTypes) = ⟨ctx.pktVal x k 3, ha⟩ := Fin.ext (by dsimp [s0]; omega)
                            have hs0_t : c_j.eval x (cond s0) = true := by
                              rw [hcond_v s0, if_neg hs0_nH, hval, Bool.true_and, decide_eq_true_eq]; exact ⟨ht3, by dsimp [s0]; omega⟩
                            have hs0_u : ∀ s : Fin M_sel, s ≠ s0 → c_j.eval x (cond s) = false := fun s hne => by
                              rw [hcond_v s, hval, Bool.true_and]; split_ifs with hs
                              · exact decide_eq_false (fun h => ht1 h.1)
                              · exact decide_eq_false (fun h => hne (Fin.ext (by dsimp [s0]; omega)))
                            have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (vals s0 b) := by
                              funext b; rw [evOut x b]
                              exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).1 s0 hs0_t hs0_u
                            rw [hev_f]; dsimp only [vals]; rw [dif_neg hs0_nH]
                            generalize h_au : (⟨s0.1 - ctx.H, by dsimp [s0]; omega⟩ : Fin ctx.numAuxTypes) = au
                            have hau_eq : au = ⟨ctx.pktVal x k 3, ha⟩ := by rw [← h_au]; exact hs0_sub
                            subst hau_eq
                            by_cases hi : i.1 < (ctx.auxNet ⟨ctx.pktVal x k 3, ha⟩).numVerts
                            · rw [dif_pos hi, dif_pos hi, ctx.bitsToNat_constVecW evTj x ctx.pBits _ (lt_trans (ZMod.val_lt _) hp_lt), ZMod.natCast_zmod_val]
                            · rw [dif_neg hi, dif_neg hi]; exact hone_eq
                          · rw [dif_neg ha]
                            have hallF : ∀ s : Fin M_sel, c_j.eval x (cond s) = false := fun s => by
                              rw [hcond_v s, hval, Bool.true_and]; split_ifs with hs
                              · exact decide_eq_false (fun h => ht1 h.1)
                              · exact decide_eq_false (fun h => ha (by omega))
                            have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (oneW b) := by
                              funext b; rw [evOut x b]
                              exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).2 hallF
                            rw [hev_f]; exact hone_eq
                        · rw [dif_neg ht3]
                          have hallF : ∀ s : Fin M_sel, c_j.eval x (cond s) = false := fun s => by
                            rw [hcond_v s, hval, Bool.true_and]; split_ifs
                            · exact decide_eq_false (fun h => ht1 h.1)
                            · exact decide_eq_false (fun h => ht3 h.1)
                          have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (oneW b) := by
                            funext b; rw [evOut x b]
                            exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).2 hallF
                          rw [hev_f]; exact hone_eq
                    · rw [dif_neg hval]
                      have hvalF : ctx.validBit x = false := Bool.eq_false_iff.mpr hval
                      have hallF : ∀ s : Fin M_sel, c_j.eval x (cond s) = false := fun s => by
                        rw [hcond_v s, hvalF]; split_ifs <;> simp
                      have hev_f : (fun b : Fin ctx.pBits => c_z.eval x (outW b)) = fun b => c_j.eval x (oneW b) := by
                        funext b; rw [evOut x b]
                        exact (foldl_select_unique (fun s => c_j.eval x (cond s)) (fun s => c_j.eval x (vals s b)) _).2 hallF
                      rw [hev_f]; exact hone_eq)
              exact ⟨c_o, arrA, eo, by omega, fun idx => (harrA idx).1, fun x idx => (harrA idx).2 x⟩)
        exact ⟨cb, arrI, eb, lb, fun i => (harrI i).1, fun x i => (harrI i).2 x⟩)
  exact ⟨c7, r1Tab, e7, l7, fun k => (hr1Tab k).1, fun x k => (hr1Tab k).2 x⟩

/-- Step 4.6d: Assemble full `portEdgeOut` and `tableBitOut` wires for `ctx.cellEvalNet`. -/
private lemma build_netOutputs (c0 : BCirc ctx.ℓ) (wTrue : ℕ)
    (hT : wTrue < ctx.ℓ + 1 + c0.len) (evT : ∀ x, c0.eval x wTrue = true)
    (wValid : ℕ) (hVal : wValid < ctx.ℓ + 1 + c0.len) (evVal : ∀ x, c0.eval x wValid = ctx.validBit x)
    (rIsOut : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ)
    (rEdge : Fin ctx.N_pkt → Fin ctx.M_ext → Fin ctx.eBits → ℕ)
    (rZeta : Fin ctx.N_pkt → Fin ctx.M_ext → ℕ)
    (hrO : ∀ k p', rIsOut k p' < ctx.ℓ + 1 + c0.len)
    (hrE : ∀ k p' b, rEdge k p' b < ctx.ℓ + 1 + c0.len)
    (hrZ : ∀ k p', rZeta k p' < ctx.ℓ + 1 + c0.len)
    (evR : ∀ x k p',
      c0.eval x (rIsOut k p') = (ctx.portRoute x k p').2.1 ∧
      c0.eval x (rZeta k p') = (ctx.portRoute x k p').2.2.2.2 ∧
      (ctx.validBit x = true →
        bitsToNat (fun b : Fin ctx.eBits => c0.eval x (rEdge k p' b)) = (ctx.portRoute x k p').2.2.2.1))
    (rootTabW : Fin ctx.N_pkt → Fin ctx.nV_r → Fin 8 → ℕ)
    (hRT : ∀ k i idx, rootTabW k i idx < ctx.ℓ + 1 + c0.len)
    (evRT : ∀ x k i idx,
      (if c0.eval x (rootTabW k i idx) then (1 : ZMod p) else 0) =
        ctx.rootVertTable x k i (fun q => fin8ToA idx ⟨q.1, lt_of_lt_of_le q.2 (ctx.hdeg_r i)⟩)) :
    ∃ (c' : BCirc ctx.ℓ)
      (portEdgeOut : Fin ctx.V_tot → Fin 3 → Fin ctx.eBits → ℕ)
      (tableBitOut : Fin ctx.V_tot → (Fin 3 → Bool) → Fin ctx.pBits → ℕ),
      c0.Ext c' ∧
      c'.len ≤ c0.len + 250 * ctx.N_pkt ^ 2 * ctx.K_sz ^ 3 ∧
      (∀ v q b, portEdgeOut v q b < ctx.ℓ + 1 + c'.len) ∧
      (∀ v a b, tableBitOut v a b < ctx.ℓ + 1 + c'.len) ∧
      (∀ x (v : Fin ctx.V_tot) (q : Fin 3) (hq : q.1 < ctx.vertDeg x v),
        bitsToNat (fun b : Fin ctx.eBits => c'.eval x (portEdgeOut v q b)) =
          (ctx.vertWire x v ⟨q.1, hq⟩).elim Fin.val Fin.elim0) ∧
      (∀ x (v : Fin ctx.V_tot) (a : Fin 3 → Bool),
        (bitsToNat (fun b : Fin ctx.pBits => c'.eval x (tableBitOut v a b)) : ZMod p) =
          ctx.vertTable x v (fun q => a ⟨q.1, lt_of_lt_of_le q.2 (ctx.vertDeg_le_three x v)⟩)) := by
  have hK := ctx.K_sz_bounds
  have hN := ctx.N_pkt_pos
  have hp_lt : p < 2 ^ ctx.pBits := by
    dsimp only [pBits]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) p
  have h1_lt_p : 1 < 2 ^ ctx.pBits := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
    omega
  obtain ⟨c5, origSel, auxSel, privActW, bundActW, pinW, e05, l05,
      horigSel, evOrigSel, hauxSel, evAuxSel, hprivActW, evPrivActW,
      hbundActW, evBundActW, hpinW, evPinW⟩ :=
    ctx.build_netSelectors c0 wTrue hT evT wValid hVal evVal rIsOut rZeta hrO hrZ
      (fun x k p' => ⟨(evR x k p').1, (evR x k p').2.1⟩)
  have hT5 : wTrue < ctx.ℓ + 1 + c5.len := lt_of_lt_of_le hT (by have := e05.le_len; omega)
  have evT5 : ∀ x, c5.eval x wTrue = true := fun x => (e05.eval_mono x wTrue hT).trans (evT x)
  obtain ⟨c6, r1Edge, e6, l6, hr1Edge, evR1Edge⟩ :=
    ctx.build_r1Edge c5 wTrue hT5 evT5 rEdge
      (fun k p' b => lt_of_lt_of_le (hrE k p' b) (by have := e05.le_len; omega))
      (fun x k p' hval => by
        rw [show (fun b => c5.eval x (rEdge k p' b)) = fun b => c0.eval x (rEdge k p' b) from
          funext fun b => e05.eval_mono x _ (hrE k p' b)]
        exact (evR x k p').2.2 hval)
      origSel auxSel
      (fun k v => (horigSel k v).1) (fun x k v => (evOrigSel x k v).1)
      (fun k a => (hauxSel k a).1) (fun x k a => (evAuxSel x k a).1)
  let e06 := e05.trans e6
  have hT6 : wTrue < ctx.ℓ + 1 + c6.len := lt_of_lt_of_le hT5 (by have := e6.le_len; omega)
  have evT6 : ∀ x, c6.eval x wTrue = true := fun x => (e6.eval_mono x wTrue hT5).trans (evT5 x)
  obtain ⟨c7, r1Tab, e7, l7, hr1Tab, evR1Tab⟩ :=
    ctx.build_r1Tab c6 wTrue hT6 evT6 rootTabW
      (fun k i idx => lt_of_lt_of_le (hRT k i idx) (by have := e06.le_len; omega))
      (fun x k i idx => by rw [e06.eval_mono x _ (hRT k i idx)]; exact evRT x k i idx)
      origSel auxSel
      (fun k v => lt_of_lt_of_le (horigSel k v).2 (by have := e6.le_len; omega))
      (fun x k v => (e6.eval_mono x _ (horigSel k v).2).trans (evOrigSel x k v).2)
      (fun k a => lt_of_lt_of_le (hauxSel k a).2 (by have := e6.le_len; omega))
      (fun x k a => (e6.eval_mono x _ (hauxSel k a).2).trans (evAuxSel x k a).2)
  let M_sel := ctx.H + ctx.numAuxTypes
  have hT7 : wTrue < ctx.ℓ + 1 + c7.len := lt_of_lt_of_le hT6 (by have := e7.le_len; omega)
  have evT7 : ∀ x, c7.eval x wTrue = true := fun x => (e7.eval_mono x wTrue hT6).trans (evT6 x)
  let portEdgeOut : Fin ctx.V_tot → Fin 3 → Fin ctx.eBits → ℕ := fun v q =>
    if h1 : v.1 < ctx.N_pkt * ctx.M_V then
      have hMV : 0 < ctx.M_V := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
      r1Edge (ctx.vMemK v h1) ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ q
    else if h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) then
      ctx.constVecW wTrue ctx.eBits (ctx.ePin (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).1
    else if h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) then
      ctx.constVecW wTrue ctx.eBits (ctx.ePriv (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2)).1
    else
      ctx.constVecW wTrue ctx.eBits (ctx.eBundle (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3)).1
  let tableBitOut : Fin ctx.V_tot → (Fin 3 → Bool) → Fin ctx.pBits → ℕ := fun v a =>
    if h1 : v.1 < ctx.N_pkt * ctx.M_V then
      have hMV : 0 < ctx.M_V := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
      r1Tab (ctx.vMemK v h1) ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ (aToFin8 a)
    else if h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext) then
      let pw := pinW (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)
      fun b => if b.1 = 0 then (if a ⟨0, by norm_num⟩ then pw.1 else pw.2) else ctx.ℓ
    else if h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E) then
      if a ⟨0, by norm_num⟩ then
        fun b => if b.1 = 0 then privActW (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) else ctx.ℓ
      else ctx.constVecW wTrue ctx.pBits 1
    else
      if a ⟨0, by norm_num⟩ then
        fun b => if b.1 = 0 then bundActW (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) else ctx.ℓ
      else ctx.constVecW wTrue ctx.pBits 1
  refine ⟨c7, portEdgeOut, tableBitOut, e06.trans e7, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gate count bound ≤ 250 * N_pkt^2 * K_sz^3
    have hN2 : ctx.N_pkt ≤ ctx.N_pkt ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hN
    have hK2 : ctx.K_sz ≤ ctx.K_sz ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hK.2.2.1
    have hK3 : ctx.K_sz ^ 2 ≤ ctx.K_sz ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hK.2.2.1
    have hK13 : ctx.K_sz ≤ ctx.K_sz ^ 3 := le_trans hK2 hK3
    have hMsel : M_sel ≤ 2 * ctx.K_sz := by dsimp [M_sel]; omega
    let NK := ctx.N_pkt ^ 2 * ctx.K_sz ^ 3
    have h1b : ctx.N_pkt * (ctx.H * (4 * ctx.w + 8)) ≤ 6 * NK := by
      calc ctx.N_pkt * (ctx.H * (4 * ctx.w + 8))
          ≤ ctx.N_pkt * (ctx.K_sz * (6 * ctx.K_sz)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.2.2.2.2.1 (by omega))
        _ = 6 * (ctx.N_pkt * ctx.K_sz ^ 2) := by ring
        _ ≤ 6 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN2 hK3)
    have h2b : ctx.N_pkt * (ctx.numAuxTypes * (4 * ctx.w + 8)) ≤ 6 * NK := by
      calc ctx.N_pkt * (ctx.numAuxTypes * (4 * ctx.w + 8))
          ≤ ctx.N_pkt * (ctx.K_sz * (6 * ctx.K_sz)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.2.2.2.2.2.2.1 (by omega))
        _ = 6 * (ctx.N_pkt * ctx.K_sz ^ 2) := by ring
        _ ≤ 6 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN2 hK3)
    have h3b : ctx.N_pkt * (ctx.M_E * (ctx.numAuxTypes + 3)) ≤ 4 * NK := by
      calc ctx.N_pkt * (ctx.M_E * (ctx.numAuxTypes + 3))
          ≤ ctx.N_pkt * (ctx.K_sz * (4 * ctx.K_sz)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.2.1 (by omega))
        _ = 4 * (ctx.N_pkt * ctx.K_sz ^ 2) := by ring
        _ ≤ 4 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN2 hK3)
    have h4b : ctx.N_pkt * (ctx.M_W * (6 * ctx.w + 8)) ≤ 8 * NK := by
      calc ctx.N_pkt * (ctx.M_W * (6 * ctx.w + 8))
          ≤ ctx.N_pkt * (ctx.K_sz * (8 * ctx.K_sz)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.2.2.2.1 (by omega))
        _ = 8 * (ctx.N_pkt * ctx.K_sz ^ 2) := by ring
        _ ≤ 8 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN2 hK3)
    have h5b : ctx.N_pkt * (ctx.M_ext * 3) ≤ 3 * NK := by
      calc ctx.N_pkt * (ctx.M_ext * 3)
          ≤ ctx.N_pkt * (ctx.K_sz * 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK.2.2.2.2.2.2.1)
        _ = 3 * (ctx.N_pkt * ctx.K_sz) := by ring
        _ ≤ 3 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN2 hK13)
    have h6b : ctx.N_pkt * (ctx.M_V * (3 * (M_sel * (3 * ctx.eBits)))) ≤ 54 * NK := by
      calc ctx.N_pkt * (ctx.M_V * (3 * (M_sel * (3 * ctx.eBits))))
          ≤ ctx.N_pkt * (ctx.K_sz * (3 * ((2 * ctx.K_sz) * (3 * (3 * ctx.N_pkt * ctx.K_sz))))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul hMsel (Nat.mul_le_mul_left _ hK.2.2.2.2.2.2.2.2.2.2.2.2.2))))
        _ = 54 * NK := by dsimp only [NK]; ring
    have h7b : ctx.N_pkt * (ctx.M_V * (8 * (M_sel * (3 * ctx.pBits)))) ≤ 48 * NK := by
      calc ctx.N_pkt * (ctx.M_V * (8 * (M_sel * (3 * ctx.pBits))))
          ≤ ctx.N_pkt * (ctx.K_sz * (8 * ((2 * ctx.K_sz) * (3 * ctx.K_sz)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hK.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul hMsel (Nat.mul_le_mul_left _ hK.2.2.2.2.2.2.2.2.2.2.2.2.1))))
        _ = 48 * (ctx.N_pkt * ctx.K_sz ^ 3) := by ring
        _ ≤ 48 * NK := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN2)
    have h250 : 250 * ctx.N_pkt ^ 2 * ctx.K_sz ^ 3 = 250 * NK := by dsimp only [NK]; ring
    dsimp only [M_sel] at h6b h7b
    omega
  · -- portEdgeOut wire bounds
    intro v q b; dsimp only [portEdgeOut]; split_ifs with h1 h2 h3
    · exact lt_of_lt_of_le (hr1Edge _ _ q b) (by have := e7.le_len; omega)
    · exact ctx.constVecW_lt hT7 _ _ _
    · exact ctx.constVecW_lt hT7 _ _ _
    · exact ctx.constVecW_lt hT7 _ _ _
  · -- tableBitOut wire bounds
    intro v a b; dsimp only [tableBitOut]
    by_cases h1 : v.1 < ctx.N_pkt * ctx.M_V
    · rw [dif_pos h1]; exact hr1Tab _ _ _ b
    · rw [dif_neg h1]
      by_cases h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
      · rw [dif_pos h2]; split_ifs
        · exact lt_of_lt_of_le (hpinW _ _).1 (by have := (e6.trans e7).le_len; omega)
        · exact lt_of_lt_of_le (hpinW _ _).2 (by have := (e6.trans e7).le_len; omega)
        · omega
      · rw [dif_neg h2]
        by_cases h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
        · rw [dif_pos h3]
          by_cases ha : a ⟨0, by norm_num⟩ = true
          · rw [if_pos ha]; split_ifs
            · exact lt_of_lt_of_le (hprivActW _ _) (by have := (e6.trans e7).le_len; omega)
            · omega
          · rw [if_neg ha]; exact ctx.constVecW_lt hT7 _ _ _
        · rw [dif_neg h3]
          by_cases ha : a ⟨0, by norm_num⟩ = true
          · rw [if_pos ha]; split_ifs
            · exact lt_of_lt_of_le (hbundActW _ _) (by have := (e6.trans e7).le_len; omega)
            · omega
          · rw [if_neg ha]; exact ctx.constVecW_lt hT7 _ _ _
  · -- portEdgeOut correctness
    intro x v q hq
    dsimp only [portEdgeOut]; unfold vertWire
    by_cases h1 : v.1 < ctx.N_pkt * ctx.M_V
    · rw [dif_pos h1, dif_pos h1]
      have hMV : 0 < ctx.M_V := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
      have hq' : q.1 < ctx.memVertDeg x (ctx.vMemK v h1) (v.1 % ctx.M_V) := by
        simp only [vertDeg, h1, dite_true] at hq; exact hq
      rw [show (fun b => c7.eval x (r1Edge (ctx.vMemK v h1) ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ q b)) =
          fun b => c6.eval x (r1Edge (ctx.vMemK v h1) ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ q b) from
          funext fun b => e7.eval_mono x _ (hr1Edge _ _ q b)]
      exact evR1Edge x _ ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ q hq'
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
      · rw [dif_pos h2, dif_pos h2]
        exact ctx.bitsToNat_constVecW evT7 x ctx.eBits _ (lt_trans (ctx.ePin _ _).2 ctx.E_tot_lt_pow_eBits)
      · rw [dif_neg h2, dif_neg h2]
        by_cases h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
        · rw [dif_pos h3, dif_pos h3]
          exact ctx.bitsToNat_constVecW evT7 x ctx.eBits _ (lt_trans (ctx.ePriv _ _).2 ctx.E_tot_lt_pow_eBits)
        · rw [dif_neg h3, dif_neg h3]
          exact ctx.bitsToNat_constVecW evT7 x ctx.eBits _ (lt_trans (ctx.eBundle _ _).2 ctx.E_tot_lt_pow_eBits)
  · -- tableBitOut correctness
    intro x v a
    have hbit0_c7 : ∀ w : ℕ, w < ctx.ℓ + 1 + c7.len →
        (bitsToNat (fun b : Fin ctx.pBits => c7.eval x (if b.1 = 0 then w else ctx.ℓ)) : ZMod p) =
          if c7.eval x w then (1 : ZMod p) else 0 := by
      intro w _
      have hsum : bitsToNat (fun b : Fin ctx.pBits => c7.eval x (if b.1 = 0 then w else ctx.ℓ)) =
          if c7.eval x w then 1 else 0 := by
        unfold bitsToNat
        rw [Finset.sum_eq_single (⟨0, hK.2.2.2.1⟩ : Fin ctx.pBits)]
        · simp
        · intro b _ hne
          have hne0 : b.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [hne0, ctx.eval_false c7 x]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]; cases c7.eval x w <;> simp
    dsimp only [tableBitOut]; unfold vertTable
    by_cases h1 : v.1 < ctx.N_pkt * ctx.M_V
    · rw [dif_pos h1, dif_pos h1]
      have hMV : 0 < ctx.M_V := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
      rw [evR1Tab x (ctx.vMemK v h1) ⟨v.1 % ctx.M_V, Nat.mod_lt _ hMV⟩ (aToFin8 a)]
      simp only [fin8ToA_aToFin8]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext)
      · rw [dif_pos h2, dif_pos h2]
        have hp1 := evPinW x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)
        dsimp only at hp1
        set target := if ctx.validBit x && (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.1
          then (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.2.2.2 else false
        have hbw : (if a ⟨0, by norm_num⟩ then (pinW (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).1
                    else (pinW (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2) < ctx.ℓ + 1 + c7.len := by
          split_ifs
          · exact lt_of_lt_of_le (hpinW _ _).1 (by have := (e6.trans e7).le_len; omega)
          · exact lt_of_lt_of_le (hpinW _ _).2 (by have := (e6.trans e7).le_len; omega)
        rw [hbit0_c7 _ hbw]
        dsimp only
        have ha0_eq : ∀ h : 0 < 3, a ⟨0, h⟩ = a 0 := fun _ => rfl
        simp only [ha0_eq]
        cases ha0 : a 0
        · simp only [Bool.false_eq_true, ite_false]
          rw [(e6.trans e7).eval_mono x _ (hpinW _ _).2, hp1.2]
          cases hvb : ctx.validBit x <;> cases hro : (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.1 <;>
            cases hrz : (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.2.2.2 <;>
            simp [target, hvb, hro, hrz]
        · simp only [ite_true]
          rw [(e6.trans e7).eval_mono x _ (hpinW _ _).1, hp1.1]
          cases hvb : ctx.validBit x <;> cases hro : (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.1 <;>
            cases hrz : (ctx.portRoute x (ctx.vPinK v h2 h1) (ctx.vPinP v h2 h1)).2.2.2.2 <;>
            simp [target, hvb, hro, hrz]
      · rw [dif_neg h2, dif_neg h2]
        by_cases h3 : v.1 < ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E)
        · rw [dif_pos h3, dif_pos h3]
          by_cases hp : ctx.privActive x (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) = true
          · rw [dif_pos hp]
            have ha0_eq : ∀ h : 0 < 3, a ⟨0, h⟩ = a 0 := fun _ => rfl
            simp only [ha0_eq]
            cases ha0 : a 0
            · simp only [Bool.false_eq_true, ite_false]
              rw [ctx.bitsToNat_constVecW evT7 x ctx.pBits 1 h1_lt_p]; simp
            · simp only [ite_true]
              rw [hbit0_c7 _ (lt_of_lt_of_le (hprivActW _ _) (by have := (e6.trans e7).le_len; omega)),
                  (e6.trans e7).eval_mono x _ (hprivActW _ _),
                  evPrivActW x _ _, hp]; simp
          · rw [dif_neg hp]; dsimp only
            have hpF : ctx.privActive x (ctx.vKillPrivK v h3 h2) (ctx.vKillPrivE v h3 h2) = false := Bool.eq_false_iff.mpr hp
            have ha0_eq : ∀ h : 0 < 3, a ⟨0, h⟩ = a 0 := fun _ => rfl
            simp only [ha0_eq]
            cases ha0 : a 0
            · simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
              rw [ctx.bitsToNat_constVecW evT7 x ctx.pBits 1 h1_lt_p]; simp
            · simp only [ite_true, Bool.true_beq, Bool.false_eq_true, ite_false]
              rw [hbit0_c7 _ (lt_of_lt_of_le (hprivActW _ _) (by have := (e6.trans e7).le_len; omega)),
                  (e6.trans e7).eval_mono x _ (hprivActW _ _),
                  evPrivActW x _ _, hpF]; simp
        · rw [dif_neg h3, dif_neg h3]
          by_cases hb : ctx.bundleActive x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) = true
          · rw [dif_pos hb]
            have ha0_eq : ∀ h : 0 < 3, a ⟨0, h⟩ = a 0 := fun _ => rfl
            simp only [ha0_eq]
            cases ha0 : a 0
            · simp only [Bool.false_eq_true, ite_false]
              rw [ctx.bitsToNat_constVecW evT7 x ctx.pBits 1 h1_lt_p]; simp
            · simp only [ite_true]
              rw [hbit0_c7 _ (lt_of_lt_of_le (hbundActW _ _) (by have := (e6.trans e7).le_len; omega)),
                  (e6.trans e7).eval_mono x _ (hbundActW _ _),
                  evBundActW x _ _, hb]; simp
          · rw [dif_neg hb]; dsimp only
            have hbF : ctx.bundleActive x (ctx.vKillBundK v h3) (ctx.vKillBundOff v h3) = false := Bool.eq_false_iff.mpr hb
            have ha0_eq : ∀ h : 0 < 3, a ⟨0, h⟩ = a 0 := fun _ => rfl
            simp only [ha0_eq]
            cases ha0 : a 0
            · simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
              rw [ctx.bitsToNat_constVecW evT7 x ctx.pBits 1 h1_lt_p]; simp
            · simp only [ite_true, Bool.true_beq, Bool.false_eq_true, ite_false]
              rw [hbit0_c7 _ (lt_of_lt_of_le (hbundActW _ _) (by have := (e6.trans e7).le_len; omega)),
                  (e6.trans e7).eval_mono x _ (hbundActW _ _),
                  evBundActW x _ _, hbF]; simp

/-- Step 4.7: Full polynomial trivalent volume bound for `ctx.cellEvalNet` via `trace_network.1`. -/
private lemma cellEvalNet_netVol_le (C₁ : ℕ)
    (hTr1 : ∀ (p' : ℕ) [Fact (Nat.Prime p')] (ℓ V E g : ℕ)
      (in1 in2 : Fin g → ℕ)
      (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
      (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
      (gateFn : Fin g → Bool → Bool → Bool)
      (edgeActOut : Fin E → Fin (ℓ + 1 + g))
      (portEdgeOut : Fin V → Fin 3 → Fin (Nat.clog 2 (E + 1)) → Fin (ℓ + 1 + g))
      (tableBitOut : Fin V → (Fin 3 → Bool) → Fin (Nat.log2 p' + 1) → Fin (ℓ + 1 + g))
      (N : (Fin ℓ → Bool) → TensorNet (ZMod p') 0)
      (hN : ∀ x, (N x).isTrivalent ∧ (N x).numVerts ≤ V ∧ (N x).numIntEdges ≤ E),
      let circEval : (Fin ℓ → Bool) → Fin (ℓ + 1 + g) → Bool := fun x =>
        Fin.foldl g
          (fun wv i =>
            Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
              (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                        (wv ⟨in2 i, by have := hin2 i; omega⟩)))
          (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false)
      (∀ x (e : Fin E), circEval x (edgeActOut e) = decide (e.1 < (N x).numIntEdges)) →
      (∀ x (v : Fin V) (hv : v.1 < (N x).numVerts) (q : Fin 3)
          (hq : q.1 < (N x).deg ⟨v.1, hv⟩),
        bitsToNat (fun b => circEval x (portEdgeOut v q b)) =
          ((N x).wire ⟨v.1, hv⟩ ⟨q.1, hq⟩).elim Fin.val Fin.elim0) →
      (∀ x (v : Fin V) (a : Fin 3 → Bool),
        (bitsToNat (fun b => circEval x (tableBitOut v a b)) : ZMod p') =
          if hv : v.1 < (N x).numVerts then
            (N x).table ⟨v.1, hv⟩
              (fun q => a ⟨q.1, lt_of_lt_of_le q.2 ((hN x).1 ⟨v.1, hv⟩)⟩)
          else 1) →
      netVol (ZMod p') (fun x : Fin ℓ → Bool => (N x).eval Fin.elim0) ≤
        C₁ * (g + V * E + V * (Nat.log2 p' + 1) + E + ℓ + 1)) :
    netVol (ZMod p) (fun x : Fin ctx.ℓ → Bool => (ctx.cellEvalNet x).eval Fin.elim0) ≤
      max 1 (1000 * C₁) * ((ctx.N_pkt + 1) ^ 3 * ctx.K_sz ^ 4 + ctx.ℓ + 1) := by
  have hK := ctx.K_sz_bounds
  have hN := ctx.N_pkt_pos
  obtain ⟨c0, wTrue, _, l0, hT0, evT0⟩ := mk_const (BCirc.empty ctx.ℓ) true
  obtain ⟨c1, wValid, e1, l1, hwValid, evValid⟩ := ctx.build_validBit c0 wTrue hT0 evT0
  have hT1 : wTrue < ctx.ℓ + 1 + c1.len := lt_of_lt_of_le hT0 (by have := e1.le_len; omega)
  have evT1 : ∀ x, c1.eval x wTrue = true := fun x => (e1.eval_mono x wTrue hT0).trans (evT0 x)
  obtain ⟨c2, ownF, ownB, ownW, e2, l2, hOF, hOB, hOW, evOwn⟩ := ctx.build_bundleOwners c1 wTrue hT1 evT1
  have hT2 : wTrue < ctx.ℓ + 1 + c2.len := lt_of_lt_of_le hT1 (by have := e2.le_len; omega)
  have evT2 : ∀ x, c2.eval x wTrue = true := fun x => (e2.eval_mono x wTrue hT1).trans (evT1 x)
  obtain ⟨c3, rIsOut, rEdge, rZeta, e3, l3, hrO, hrE, hrZ, evR⟩ :=
    ctx.build_portRoutes c2 wTrue hT2 evT2 ownF ownB ownW hOF hOB hOW evOwn
  have hT3 : wTrue < ctx.ℓ + 1 + c3.len := lt_of_lt_of_le hT2 (by have := e3.le_len; omega)
  have evT3 : ∀ x, c3.eval x wTrue = true := fun x => (e3.eval_mono x wTrue hT2).trans (evT2 x)
  obtain ⟨c4, rootTabW, e4, l4, hRT, evRT⟩ := ctx.build_rootTabs c3 wTrue hT3 evT3
  have hT4 : wTrue < ctx.ℓ + 1 + c4.len := lt_of_lt_of_le hT3 (by have := e4.le_len; omega)
  have evT4 : ∀ x, c4.eval x wTrue = true := fun x => (e4.eval_mono x wTrue hT3).trans (evT3 x)
  have hVal4 : wValid < ctx.ℓ + 1 + c4.len := lt_of_lt_of_le hwValid (by have := ((e2.trans e3).trans e4).le_len; omega)
  have evVal4 : ∀ x, c4.eval x wValid = ctx.validBit x := fun x => (((e2.trans e3).trans e4).eval_mono x wValid hwValid).trans (evValid x)
  obtain ⟨c5, portEdgeOut, tableBitOut, e5, l5, hPE, hTB, evPE, evTB⟩ :=
    ctx.build_netOutputs c4 wTrue hT4 evT4 wValid hVal4 evVal4 rIsOut rEdge rZeta
      (fun k p' => lt_of_lt_of_le (hrO k p') (by have := e4.le_len; omega))
      (fun k p' b => lt_of_lt_of_le (hrE k p' b) (by have := e4.le_len; omega))
      (fun k p' => lt_of_lt_of_le (hrZ k p') (by have := e4.le_len; omega))
      (fun x k p' => by
        obtain ⟨a1, a2, a3⟩ := evR x k p'
        exact ⟨(e4.eval_mono x _ (hrO k p')).trans a1, (e4.eval_mono x _ (hrZ k p')).trans a2,
          fun hval => by rw [show (fun b => c4.eval x (rEdge k p' b)) = fun b => c3.eval x (rEdge k p' b) from funext fun b => e4.eval_mono x _ (hrE k p' b)]; exact a3 hval⟩)
      rootTabW hRT evRT
  have hT5 : wTrue < ctx.ℓ + 1 + c5.len := lt_of_lt_of_le hT4 (by have := e5.le_len; omega)
  have evT5 : ∀ x, c5.eval x wTrue = true := fun x => (e5.eval_mono x wTrue hT4).trans (evT4 x)
  obtain ⟨in1, in2, hin1, hin2, gateFn, hfold⟩ := evalRev_eq_foldl c5
  have hvol := hTr1 p ctx.ℓ ctx.V_tot ctx.E_tot c5.len in1 in2 hin1 hin2 gateFn
    (fun _ => ⟨wTrue, hT5⟩)
    (fun v q b => ⟨portEdgeOut v q b, hPE v q b⟩)
    (fun v a b => ⟨tableBitOut v a b, hTB v a b⟩)
    ctx.cellEvalNet
    (fun x => ⟨ctx.cellEvalNet_isTrivalent x, le_rfl, le_rfl⟩)
    (fun x e => by dsimp only; rw [hfold x ⟨wTrue, hT5⟩, evT5 x]; exact (decide_eq_true e.2).symm)
    (fun x v hv q hq =>
      (congrArg bitsToNat (funext fun b => hfold x ⟨portEdgeOut v q b, hPE v q b⟩)).trans
        (evPE x v q hq))
    (fun x v a => by
      have hLHS := (congrArg (fun n : ℕ => (n : ZMod p))
        (congrArg bitsToNat (funext fun b => hfold x ⟨tableBitOut v a b, hTB v a b⟩))).trans
        (evTB x v a)
      refine hLHS.trans ?_
      symm
      exact dif_pos (show v.1 < (ctx.cellEvalNet x).numVerts from v.2))
  -- Final elementary polynomial bound: `c5.len + V_tot * E_tot + V_tot * pBits + E_tot + ℓ + 1 ≤ 1000 * ((N_pkt + 1)^3 * K_sz^4 + ℓ + 1)`
  have heB : ctx.eBits ≤ 3 * (ctx.N_pkt * ctx.K_sz) := by
    rw [← mul_assoc]; exact hK.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hN13 : ctx.N_pkt ^ 3 ≤ (ctx.N_pkt + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hN12 : ctx.N_pkt ^ 2 ≤ ctx.N_pkt ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN
  have hN11 : ctx.N_pkt ≤ ctx.N_pkt ^ 3 := le_trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ hN) hN12
  have hK12 : ctx.K_sz ≤ ctx.K_sz ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hK.2.2.1
  have hK23 : ctx.K_sz ^ 2 ≤ ctx.K_sz ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hK.2.2.1
  have hK34 : ctx.K_sz ^ 3 ≤ ctx.K_sz ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hK.2.2.1
  have hK14 : ctx.K_sz ≤ ctx.K_sz ^ 4 := le_trans (le_trans hK12 hK23) hK34
  have hK24 : ctx.K_sz ^ 2 ≤ ctx.K_sz ^ 4 := le_trans hK23 hK34
  let M : ℕ := (ctx.N_pkt + 1) ^ 3 * ctx.K_sz ^ 4
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK.2.2.1)
  have hNk : ∀ a b : ℕ, a ≤ 3 → b ≤ 4 → ctx.N_pkt ^ a * ctx.K_sz ^ b ≤ M := fun a b ha hb => by
    have hNa : ctx.N_pkt ^ a ≤ (ctx.N_pkt + 1) ^ 3 :=
      le_trans (Nat.pow_le_pow_right hN ha) hN13
    have hKb : ctx.K_sz ^ b ≤ ctx.K_sz ^ 4 := Nat.pow_le_pow_right hK.2.2.1 hb
    exact Nat.mul_le_mul hNa hKb
  have hb0 : c0.len ≤ 1 := by simp [BCirc.empty, BCirc.len] at l0; exact l0
  have hb1 : 200 * ctx.N_pkt ^ 2 * ctx.K_sz ≤ 200 * M := by
    have h1 := hNk 2 1 (by omega) (by omega); simp only [pow_one] at h1
    calc 200 * ctx.N_pkt ^ 2 * ctx.K_sz = 200 * (ctx.N_pkt ^ 2 * ctx.K_sz) := by ring
      _ ≤ 200 * M := Nat.mul_le_mul_left 200 h1
  have hb2 : ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20) ≤ 25 * M := by
    have hstep : 10 * ctx.w + 3 * ctx.eBits + 20 ≤ 25 * (ctx.N_pkt * ctx.K_sz) := by
      have : ctx.K_sz ≤ ctx.N_pkt * ctx.K_sz := Nat.le_mul_of_pos_left _ hN
      omega
    have hmul : ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20) ≤ 25 * (ctx.N_pkt ^ 3 * ctx.K_sz) := by
      calc ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20)
          ≤ ctx.N_pkt ^ 2 * (25 * (ctx.N_pkt * ctx.K_sz)) := Nat.mul_le_mul_left _ hstep
        _ = 25 * (ctx.N_pkt ^ 3 * ctx.K_sz) := by ring
    have := hNk 3 1 (by omega) (by omega); simp only [pow_one] at this; omega
  have hb3 : ctx.N_pkt * ctx.M_ext * ((ctx.H + 1) * (15 * ctx.w + 25) +
      ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120)) ≤ 260 * M := by
    have hA : (ctx.H + 1) * (15 * ctx.w + 25) ≤ 44 * ctx.K_sz ^ 2 := by
      calc (ctx.H + 1) * (15 * ctx.w + 25) ≤ (2 * ctx.K_sz) * (22 * ctx.K_sz) := Nat.mul_le_mul (by omega) (by omega)
        _ = 44 * ctx.K_sz ^ 2 := by ring
    have hB : 60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120 ≤ 135 * (ctx.N_pkt * ctx.K_sz ^ 2) := by
      have hw2 : ctx.w ^ 2 ≤ ctx.K_sz ^ 2 := Nat.pow_le_pow_left hK.2.1 2
      have h1 : ctx.K_sz ≤ ctx.N_pkt * ctx.K_sz ^ 2 := le_trans hK12 (Nat.le_mul_of_pos_left _ hN)
      have h2 : ctx.N_pkt * ctx.K_sz ≤ ctx.N_pkt * ctx.K_sz ^ 2 := Nat.mul_le_mul_left _ hK12
      have h3 : ctx.K_sz ^ 2 ≤ ctx.N_pkt * ctx.K_sz ^ 2 := Nat.le_mul_of_pos_left _ hN
      omega
    have hAB : (ctx.H + 1) * (15 * ctx.w + 25) + ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120) ≤
        180 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) := by
      have hA' : 44 * ctx.K_sz ^ 2 ≤ 44 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) :=
        Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (Nat.pow_pos hN))
      have hB' : ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120) ≤ 135 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) := by
        calc ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120)
            ≤ ctx.N_pkt * (135 * (ctx.N_pkt * ctx.K_sz ^ 2)) := Nat.mul_le_mul_left _ hB
          _ = 135 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) := by ring
      omega
    have hmul : ctx.N_pkt * ctx.M_ext * ((ctx.H + 1) * (15 * ctx.w + 25) +
        ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120)) ≤ 180 * (ctx.N_pkt ^ 3 * ctx.K_sz ^ 3) := by
      calc ctx.N_pkt * ctx.M_ext * _ ≤ (ctx.N_pkt * ctx.K_sz) * (180 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hK.2.2.2.2.2.2.1) hAB
        _ = 180 * (ctx.N_pkt ^ 3 * ctx.K_sz ^ 3) := by ring
    have := hNk 3 3 (by omega) (by omega); omega
  have hb4 : ctx.N_pkt * (2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab))) ≤ 20 * M := by
    have hnVr : ctx.nV_r ≤ ctx.K_sz := le_trans (le_max_left _ _) hK.2.2.2.2.1
    have hinner : 2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab)) ≤ 20 * ctx.K_sz ^ 2 := by
      have h1 : ctx.nV_r * (8 * (ctx.w + ctx.g_tab)) ≤ 16 * ctx.K_sz ^ 2 := by
        calc ctx.nV_r * (8 * (ctx.w + ctx.g_tab)) ≤ ctx.K_sz * (8 * (2 * ctx.K_sz)) :=
              Nat.mul_le_mul hnVr (Nat.mul_le_mul_left _ (by omega))
          _ = 16 * ctx.K_sz ^ 2 := by ring
      omega
    have hmul : ctx.N_pkt * (2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab))) ≤ 20 * (ctx.N_pkt ^ 1 * ctx.K_sz ^ 2) := by
      calc ctx.N_pkt * _ ≤ ctx.N_pkt * (20 * ctx.K_sz ^ 2) := Nat.mul_le_mul_left _ hinner
        _ = 20 * (ctx.N_pkt ^ 1 * ctx.K_sz ^ 2) := by ring
    have := hNk 1 2 (by omega) (by omega); omega
  have hb5 : 250 * ctx.N_pkt ^ 2 * ctx.K_sz ^ 3 ≤ 250 * M := by
    have h1 := hNk 2 3 (by omega) (by omega)
    calc 250 * ctx.N_pkt ^ 2 * ctx.K_sz ^ 3 = 250 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 3) := by ring
      _ ≤ 250 * M := Nat.mul_le_mul_left 250 h1
  have hV_le : ctx.V_tot ≤ 4 * (ctx.N_pkt * ctx.K_sz) := by
    unfold V_tot
    calc ctx.N_pkt * (ctx.M_V + ctx.M_ext + ctx.M_E + ctx.M_W)
        ≤ ctx.N_pkt * (4 * ctx.K_sz) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (ctx.N_pkt * ctx.K_sz) := by ring
  have hE_le : ctx.E_tot ≤ 3 * (ctx.N_pkt * ctx.K_sz) := by
    unfold E_tot
    calc ctx.N_pkt * (ctx.M_E + ctx.M_ext + ctx.M_W)
        ≤ ctx.N_pkt * (3 * ctx.K_sz) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (ctx.N_pkt * ctx.K_sz) := by ring
  have hVE : ctx.V_tot * ctx.E_tot ≤ 12 * M := by
    have hmul : ctx.V_tot * ctx.E_tot ≤ 12 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) := by
      calc ctx.V_tot * ctx.E_tot ≤ (4 * (ctx.N_pkt * ctx.K_sz)) * (3 * (ctx.N_pkt * ctx.K_sz)) := Nat.mul_le_mul hV_le hE_le
        _ = 12 * (ctx.N_pkt ^ 2 * ctx.K_sz ^ 2) := by ring
    have := hNk 2 2 (by omega) (by omega); omega
  have hVp : ctx.V_tot * ctx.pBits ≤ 4 * M := by
    have hmul : ctx.V_tot * ctx.pBits ≤ 4 * (ctx.N_pkt ^ 1 * ctx.K_sz ^ 2) := by
      calc ctx.V_tot * ctx.pBits ≤ (4 * (ctx.N_pkt * ctx.K_sz)) * ctx.K_sz := Nat.mul_le_mul hV_le hK.2.2.2.2.2.2.2.2.2.2.2.2.1
        _ = 4 * (ctx.N_pkt ^ 1 * ctx.K_sz ^ 2) := by ring
    have := hNk 1 2 (by omega) (by omega); omega
  have hE_M : ctx.E_tot ≤ 3 * M := by
    have h1 := hNk 1 1 (by omega) (by omega); simp only [pow_one] at h1
    exact le_trans hE_le (Nat.mul_le_mul_left 3 h1)
  have hc5 : c5.len ≤ 756 * M :=
    calc c5.len ≤ c4.len + 250 * ctx.N_pkt ^ 2 * ctx.K_sz ^ 3 := l5
      _ ≤ (c3.len + ctx.N_pkt * (2 * ctx.w + 2 + ctx.nV_r * (8 * (ctx.w + ctx.g_tab)))) + 250 * M :=
          Nat.add_le_add l4 hb5
      _ ≤ ((c2.len + ctx.N_pkt * ctx.M_ext * ((ctx.H + 1) * (15 * ctx.w + 25) +
            ctx.N_pkt * (60 * ctx.w + 2 * ctx.w ^ 2 + 12 * ctx.eBits + 120))) + 20 * M) + 250 * M :=
          Nat.add_le_add_right (Nat.add_le_add l3 hb4) _
      _ ≤ (((c1.len + ctx.N_pkt ^ 2 * (10 * ctx.w + 3 * ctx.eBits + 20)) + 260 * M) + 20 * M) + 250 * M :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l2 hb3) _) _
      _ ≤ ((((c0.len + 200 * ctx.N_pkt ^ 2 * ctx.K_sz) + 25 * M) + 260 * M) + 20 * M) + 250 * M :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l1 hb2) _) _) _
      _ ≤ ((((1 + 200 * M) + 25 * M) + 260 * M) + 20 * M) + 250 * M :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hb0 hb1) _) _) _) _
      _ ≤ 756 * M := by omega
  have htot : c5.len + ctx.V_tot * ctx.E_tot + ctx.V_tot * ctx.pBits + ctx.E_tot + ctx.ℓ + 1 ≤
      1000 * (M + ctx.ℓ + 1) := by
    have hsum : c5.len + ctx.V_tot * ctx.E_tot + ctx.V_tot * ctx.pBits + ctx.E_tot ≤ 775 * M := by
      have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc5 hVE) hVp) hE_M
      omega
    omega
  calc netVol (ZMod p) (fun x : Fin ctx.ℓ → Bool => (ctx.cellEvalNet x).eval Fin.elim0)
      ≤ C₁ * (c5.len + ctx.V_tot * ctx.E_tot + ctx.V_tot * ctx.pBits + ctx.E_tot + ctx.ℓ + 1) := hvol
    _ ≤ C₁ * (1000 * (M + ctx.ℓ + 1)) := Nat.mul_le_mul_left C₁ htot
    _ = (1000 * C₁) * (M + ctx.ℓ + 1) := by rw [← mul_assoc, mul_comm C₁ 1000]
    _ ≤ max 1 (1000 * C₁) * (M + ctx.ℓ + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)

end CECtx

end SimpleOmega94.SpeedupCellEval

open SimpleOmega94

/-- Top-level solution matching `SimpleOmega94.speedup_cell_eval` byte-for-byte. -/
theorem solution :
    ∃ C_ce : ℕ, 1 ≤ C_ce ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)]
        (w ℓ s_exp ν R : ℕ) (hw : 4 ≤ w),
        10 * w ≤ ℓ → s_exp < ν → 1 ≤ R → R ≤ 2 ^ w →
        let S : ℕ := 2 ^ s_exp
        let μ : ℕ := ν - s_exp
        μ ≤ w → S < 2 ^ w →
        ∀ (H numEdges u : ℕ) (hH_pos : 1 ≤ H)
          (localDeg : Fin H → ℕ)
          (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
          (tableOf : (ℕ → BitVec w) → ∀ v : Fin H,
            (Fin μ → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
          (∀ v : Fin H, localDeg v ≤ 3 * u) →
          (∀ v : Fin H, Function.Injective (localPort v)) →
          H < 2 ^ w → numEdges < 2 ^ w → u < 2 ^ w →
          -- Root (`v = 0`) fixed-wiring trivalent template + row-table circuit
          let v0 : Fin H := ⟨0, hH_pos⟩
          ∀ (numPos0 nV_r nE_r : ℕ)
            (deg_r : Fin nV_r → ℕ)
            (wire_r : ∀ i : Fin nV_r, Fin (deg_r i) → Fin nE_r ⊕ Fin (localDeg v0))
            (hdeg_r : ∀ i : Fin nV_r, deg_r i ≤ 3)
            (hint_r : ∀ e : Fin nE_r,
              (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2)
            (hext_r : ∀ b : Fin (localDeg v0),
              (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1)
            (posOf : Fin nV_r → Fin numPos0)
            (rowOf : Fin nV_r → Fin S)
            (g_tab : ℕ)
            (in1 in2 : Fin g_tab → ℕ)
            (hin1 : ∀ i : Fin g_tab, in1 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
            (hin2 : ∀ i : Fin g_tab, in2 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
            (gateFn : Fin g_tab → Bool → Bool → Bool)
            (tabOut : Fin ((Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + g_tab)),
            (let nP := Nat.clog 2 (numPos0 + 1)
             let ℓ_tab := nP + ν + w + 3
             let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
               Fin.foldl g_tab
                 (fun wv i =>
                   Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                     (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                               (wv ⟨in2 i, by have := hin2 i; omega⟩)))
                 (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
             ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
               let D_bkt : Fin S → BitVec w := fun r =>
                 if bitsToNat x_hi * S + r.1 < R then D (bitsToNat x_hi * S + r.1) else 0
               let rootTab : ∀ i : Fin nV_r, (Fin (deg_r i) → Bool) → ZMod p := fun i a =>
                 let inp : Fin ℓ_tab → Bool := fun j =>
                   if _h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
                   else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
                   else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
                   else if _h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
                   else
                     let q := j.1 - (nP + ν + w)
                     if hq : q < deg_r i then a ⟨q, hq⟩ else false
                 if circEval inp tabOut then (1 : ZMod p) else 0
               ({ numVerts := nV_r
                  numIntEdges := nE_r
                  deg := deg_r
                  wire := wire_r
                  int_deg_le_two := hint_r
                  ext_deg_le_one := hext_r
                  table := rootTab } : TensorNet (ZMod p) (localDeg v0)).eval =
                 tableOf D v0 x_hi) →
            -- Non-root (`v ≠ 0`) constant trivalent `TensorNet`s
            ∀ (nonRootNet : ∀ (v : Fin H), v.1 ≠ 0 → TensorNet (ZMod p) (localDeg v)),
              (∀ v hv, (nonRootNet v hv).isTrivalent ∧
                (nonRootNet v hv).numVerts ≤ 2 * u ∧
                (nonRootNet v hv).numIntEdges = 0 ∧
                ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
                  (nonRootNet v hv).eval = tableOf D v x_hi) →
              -- Fixed auxiliary table dictionary with trivalent realizations
              ∀ (numAuxTypes M_auxV M_auxE M_auxArity M_W : ℕ)
                (auxArity : Fin numAuxTypes → ℕ)
                (auxTable : (a : Fin numAuxTypes) → (Fin (auxArity a) → Bool) → ZMod p)
                (auxNet : ∀ a : Fin numAuxTypes, TensorNet (ZMod p) (auxArity a)),
                numAuxTypes < 2 ^ w →
                M_auxArity < 2 ^ w →
                1 ≤ M_W → M_W < 2 ^ w →
                (∀ a : Fin numAuxTypes,
                  (auxNet a).isTrivalent ∧
                  (auxNet a).eval = auxTable a ∧
                  (auxNet a).numVerts ≤ M_auxV ∧
                  (auxNet a).numIntEdges ≤ M_auxE ∧
                  auxArity a ≤ M_auxArity) →
                -- Chunk packet encoding definitions
                let N_pkt : ℕ := ℓ / (10 * w)
                let packPkts : (Fin N_pkt → Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun pkts idx =>
                  if h : idx.1 < N_pkt * (10 * w) then
                    let k := idx.1 / (10 * w)
                    let rem := idx.1 % (10 * w)
                    have hk : k < N_pkt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
                    have hf : rem / w < 10 := Nat.div_lt_of_lt_mul (by
                      have hmod : rem < 10 * w := Nat.mod_lt idx.1 (by omega)
                      rw [mul_comm]; exact hmod)
                    (pkts ⟨k, hk⟩ ⟨rem / w, hf⟩).getLsbD (rem % w)
                  else false
                let packList : List (Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun L =>
                  packPkts (fun k => L.getD k.1 (fun _ => 0))
                let mkPkt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
                  fun a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
                    match f.1 with
                    | 0 => BitVec.ofNat w a0
                    | 1 => BitVec.ofNat w a1
                    | 2 => BitVec.ofNat w a2
                    | 3 => BitVec.ofNat w a3
                    | 4 => BitVec.ofNat w a4
                    | 5 => BitVec.ofNat w a5
                    | 6 => BitVec.ofNat w a6
                    | 7 => BitVec.ofNat w a7
                    | 8 => w8
                    | _ => 0
                ∃ U : (Fin ℓ → Bool) → ZMod p,
                  -- (1) Polynomial trivalent volume bound
                  netVol (ZMod p) U ≤
                    C_ce * ((N_pkt + 1) ^ 3 *
                      (max nV_r (max (2 * u) M_auxV) + max nE_r M_auxE +
                       max (3 * u) M_auxArity + M_W + H + S + numAuxTypes +
                       g_tab + w + Nat.log2 p + 1) ^ 4 + ℓ + 1) ∧
                  -- (2) All-zero chunk evaluates to 1
                  U (fun _ => false) = 1 ∧
                  -- (3) Exact multi-cell chunk evaluation
                  ∀ (D : ℕ → BitVec w)
                    (numOuter : ℕ) (outerW : Fin numOuter → ℕ)
                    (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
                    (m : ℕ)
                    (cellId : Fin m → ℕ)
                    (nO nA nI nT : Fin m → ℕ)
                    (origs : (r : Fin m) → Fin (nO r) → Fin H × (Fin μ → Bool))
                    (auxs : (r : Fin m) → Fin (nA r) → Fin numAuxTypes)
                    (intW : (r : Fin m) → Fin (nI r) → ℕ)
                    (att : (r : Fin m) → Fin (nT r) → Fin 7 → ℕ)
                    (origWire : (r : Fin m) → (q : Fin (nO r)) → Fin (localDeg (origs r q).1) →
                      (Σ b : Fin (nI r), Fin (intW r b)) ⊕
                      (Σ b : Fin numOuter, Fin (outerW b)))
                    (auxWire : (r : Fin m) → (a : Fin (nA r)) → Fin (auxArity (auxs r a)) →
                      (Σ b : Fin (nI r), Fin (intW r b)) ⊕
                      (Σ b : Fin numOuter, Fin (outerW b))),
                    Function.Injective cellId →
                    (∀ r : Fin m, cellId r < 2 ^ w) →
                    (∀ b : Fin numOuter, outerW b < 2 ^ w) →
                    (∀ r : Fin m,
                      nO r < 2 ^ w ∧ nA r < 2 ^ w ∧ nI r < 2 ^ w ∧ nT r < 2 ^ w ∧
                      (∀ b : Fin (nI r), intW r b ≤ M_W) ∧
                      (∀ b : Fin (nI r),
                        (Finset.univ.filter fun j : Fin (nT r) =>
                          att r j 5 = 0 ∧ att r j 6 = b.1).card ≤ 2) ∧
                      (∀ j : Fin (nT r),
                        att r j 0 ≤ 1 ∧
                        (att r j 0 = 0 → att r j 1 < nO r ∧ att r j 2 < numEdges ∧ att r j 3 ≤ 1) ∧
                        (att r j 0 = 1 → att r j 1 < nA r) ∧
                        att r j 5 ≤ 1 ∧
                        (att r j 5 = 0 → att r j 6 < nI r) ∧
                        (att r j 5 = 1 → att r j 6 < numOuter) ∧
                        (att r j 4 + (if h : att r j 5 = 1 ∧ att r j 6 < numOuter
                          then outerW ⟨att r j 6, h.2⟩ else M_W) < 2 ^ w)) ∧
                      (∀ (q : Fin (nO r)) (p' : Fin (localDeg (origs r q).1)),
                        let info := localPort (origs r q).1 p'
                        ∃ j : Fin (nT r),
                          att r j 0 = 0 ∧ att r j 1 = q.1 ∧
                          att r j 2 = info.1.1 ∧
                          att r j 3 = (if info.2.2 then 1 else 0) ∧
                          att r j 4 ≤ info.2.1.1 ∧
                          match origWire r q p' with
                          | Sum.inl ⟨b, off⟩ =>
                              att r j 5 = 0 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1
                          | Sum.inr ⟨b, off⟩ =>
                              att r j 5 = 1 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1) ∧
                      (∀ (q : Fin (nO r)) (p' : Fin (localDeg (origs r q).1)) (j : Fin (nT r)),
                        let info := localPort (origs r q).1 p'
                        att r j 0 = 0 → att r j 1 = q.1 →
                        att r j 2 = info.1.1 →
                        att r j 3 = (if info.2.2 then 1 else 0) →
                        ∀ (hlo : att r j 4 ≤ info.2.1.1),
                        (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
                           (hhi : info.2.1.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
                          origWire r q p' =
                            Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩) ∧
                        (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
                           (hhi : info.2.1.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
                          origWire r q p' =
                            Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩)) ∧
                      (∀ (a : Fin (nA r)) (p' : Fin (auxArity (auxs r a))),
                        ∃ j : Fin (nT r),
                          att r j 0 = 1 ∧ att r j 1 = a.1 ∧ att r j 4 ≤ p'.1 ∧
                          match auxWire r a p' with
                          | Sum.inl ⟨b, off⟩ =>
                              att r j 5 = 0 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1
                          | Sum.inr ⟨b, off⟩ =>
                              att r j 5 = 1 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1) ∧
                      (∀ (a : Fin (nA r)) (p' : Fin (auxArity (auxs r a))) (j : Fin (nT r)),
                        att r j 0 = 1 → att r j 1 = a.1 →
                        ∀ (hlo : att r j 4 ≤ p'.1),
                        (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
                           (hhi : p'.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
                          auxWire r a p' =
                            Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩) ∧
                        (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
                           (hhi : p'.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
                          auxWire r a p' =
                            Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩))) →
                    let cellPkts : Fin m → List (Fin 10 → BitVec w) := fun r =>
                      ((List.ofFn fun q : Fin (nO r) =>
                        let vx := origs r q
                        let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R)
                        mkPkt 1 (cellId r) q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 ::
                          if hasD then
                            List.ofFn fun row : Fin S =>
                              mkPkt 2 0 0 0 0 0 0 0
                                (if bitsToNat vx.2 * S + row.1 < R
                                 then D (bitsToNat vx.2 * S + row.1) else 0)
                          else []).flatten) ++
                      (List.ofFn fun a : Fin (nA r) =>
                        mkPkt 3 (cellId r) a.1 (auxs r a).1 0 0 0 0 0) ++
                      (List.ofFn fun b : Fin (nI r) =>
                        mkPkt 6 (cellId r) b.1 (intW r b) 0 0 0 0 0) ++
                      ((List.ofFn fun j : Fin (nT r) =>
                        if att r j 5 = 0 then
                          let b := att r j 6
                          let iw := if hb : b < nI r then intW r ⟨b, hb⟩ else 0
                          [mkPkt 4 (cellId r) (att r j 0) (att r j 1) (att r j 2)
                            (att r j 3) (att r j 4) b (BitVec.ofNat w iw)]
                        else
                          let b := att r j 6
                          let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                          let numSub := (aw + w - 1) / w
                          List.ofFn fun s : Fin numSub =>
                            let subLen := min w (aw - s.1 * w)
                            let ζWord : BitVec w := BitVec.ofNat w
                              (∑ off : Fin subLen,
                                if hb : b < numOuter then
                                  if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                                    if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                                  else 0
                                else 0)
                            mkPkt 5 (cellId r) (att r j 0) (att r j 1) (att r j 2)
                              (att r j 3) (att r j 4 + s.1 * w) subLen ζWord).flatten)
                    let allPkts : List (Fin 10 → BitVec w) := (List.ofFn cellPkts).flatten
                    allPkts.length ≤ N_pkt →
                    U (packList allPkts) =
                      ∏ r : Fin m,
                        ∑ intA : (b : Fin (nI r)) → Fin (intW r b) → Bool,
                          (∏ q : Fin (nO r),
                            let vx := origs r q
                            tableOf D vx.1 vx.2 fun p' =>
                              match origWire r q p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) *
                          (∏ a : Fin (nA r),
                            auxTable (auxs r a) fun p' =>
                              match auxWire r a p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) := by
  obtain ⟨C₁, hTr1⟩ := SimpleOmega94.trace_network.1
  refine ⟨max 1 (1000 * C₁), le_max_left _ _, ?_⟩
  intro p _ w ℓ s_exp ν R hw hℓ hsν hR1 hRw S μ hμw hSw
    H numEdges u hH_pos localDeg localPort tableOf hdeg_le hlocalPort_inj hHw hEw huw
    v0 numPos0 nV_r nE_r deg_r wire_r hdeg_r hint_r hext_r posOf rowOf
    g_tab in1 in2 hin1 hin2 gateFn tabOut hRoot_eval
    nonRootNet hNR_spec
    numAuxTypes M_auxV M_auxE M_auxArity M_W auxArity auxTable auxNet
    hAuxNw hAuxAw hMW1 hMWw hAux_spec
    N_pkt packPkts packList mkPkt
  let ctx : SimpleOmega94.SpeedupCellEval.CECtx p :=
    { w := w, ℓ := ℓ, s_exp := s_exp, ν := ν, R := R
      hw := hw, hℓ := hℓ, hsν := hsν, hR1 := hR1, hRw := hRw, hμw := hμw, hSw := hSw
      H := H, numEdges := numEdges, u := u, hH_pos := hH_pos
      localDeg := localDeg, localPort := localPort, tableOf := tableOf
      hdeg_le := hdeg_le, hlocalPort_inj := hlocalPort_inj, hHw := hHw, hEw := hEw, huw := huw
      numPos0 := numPos0, nV_r := nV_r, nE_r := nE_r, deg_r := deg_r, wire_r := wire_r
      hdeg_r := hdeg_r, hint_r := hint_r, hext_r := hext_r, posOf := posOf, rowOf := rowOf
      g_tab := g_tab, in1 := in1, in2 := in2, hin1 := hin1, hin2 := hin2, gateFn := gateFn, tabOut := tabOut
      hRoot_eval := hRoot_eval
      nonRootNet := nonRootNet, hNR_spec := hNR_spec
      numAuxTypes := numAuxTypes, M_auxV := M_auxV, M_auxE := M_auxE, M_auxArity := M_auxArity, M_W := M_W
      auxArity := auxArity, auxTable := auxTable, auxNet := auxNet
      hAuxNw := hAuxNw, hAuxAw := hAuxAw, hMW1 := hMW1, hMWw := hMWw, hAux_spec := hAux_spec }
  refine ⟨fun x => (ctx.cellEvalNet x).eval Fin.elim0, ?_, ctx.cellEvalNet_zero, ?_⟩
  · exact ctx.cellEvalNet_netVol_le C₁ hTr1
  · intro D numOuter outerW ζ m cellId nO nA nI nT origs auxs intW att origWire auxWire
      hcell_inj hcell_lt houter_lt hcells cellPkts allPkts hlen
    let cd : ctx.ChunkData :=
      { D := D, numOuter := numOuter, outerW := outerW, ζ := ζ
        m := m, cellId := cellId, nO := nO, nA := nA, nI := nI, nT := nT
        origs := origs, auxs := auxs, intW := intW, att := att
        origWire := origWire, auxWire := auxWire
        hcell_inj := hcell_inj, hcell_lt := hcell_lt, houter_lt := houter_lt, hcells := hcells }
    have hcell : cellPkts = cd.cellPkts := by
      funext r
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
      · exact congrArg List.flatten (congrArg List.ofFn (funext fun _ => rfl))
      · exact congrArg List.ofFn (funext fun _ => rfl)
      · exact congrArg List.ofFn (funext fun _ => rfl)
      · exact congrArg List.flatten (congrArg List.ofFn (funext fun _ => rfl))
    have hall : allPkts = cd.allPkts := congrArg List.flatten (congrArg List.ofFn hcell)
    have hpack : packList allPkts = cd.x := by
      rw [hall]; exact funext fun _ => rfl
    rw [hpack]
    refine (cd.cellEvalNet_eval_eq (by rw [← hall]; exact hlen)).trans ?_
    refine Finset.prod_congr rfl fun r _ => ?_
    refine Finset.sum_congr (by subsingleton) fun intA _ => ?_
    dsimp only [cd, ctx]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun q _ => congrArg _ (funext fun p' => by cases origWire r q p' <;> rfl))
      (Finset.prod_congr rfl fun a _ => congrArg _ (funext fun p' => by cases auxWire r a p' <;> rfl))
