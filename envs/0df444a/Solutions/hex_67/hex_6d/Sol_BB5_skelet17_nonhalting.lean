-- Prove2me | solution 1 for BB5.skelet17_nonhalting
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-09T16:45:54.999458+00:00
-- url     : https://prove2.me/submissions/a3076f1a-94e6-45e5-a629-dc518b4506c9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver
import Definitions.hex_38.hex_86.Def_BB5_Skelet17
import Definitions.hex_40.hex_d4.Def_BB5_Skelet17_Rules
import Theorems.hex_a6.hex_ec.Thm_BB5_skelet17_rules_run_forever

/-!
# Skelet #17 never halts: reduction to the abstract rule system

Lean port of the machine-level part of the Coq proofs of Skelet #17 (busycoq
`verify/Skelet17.v`, Coq-BB5 `BB5_Skelet17.v`, levels 0–2). Each macro step of the
abstract system `BB5.Skelet17Rules.Step` is realised by at least one machine step on the
encoded tape `lower`, and the blank tape reaches the encoding of `(1, [4, 2, 0])` after
205 steps. The remaining purely combinatorial fact, that the abstract system runs forever
from `(1, [4, 2, 0])`, is the child lemma `BB5.skelet17_rules_run_forever`.
The half-tape model and its bridge to `FCP.BusyBeaver.run` follow the accepted
Skelet #15 proof.
-/


namespace Sk17Proof
open FCP.BusyBeaver

/-! ## Layer 1: half-tape configurations -/

/-- One half of the tape, read outward from the head (index `0` is the adjacent cell). -/
def Side := ℕ → Bool

def cons (b : Bool) (s : Side) : Side := fun n => match n with
  | 0 => b
  | n + 1 => s n

def tl (s : Side) : Side := fun n => s (n + 1)

def zeros : Side := fun _ => false

theorem cons_tl (s : Side) : cons (s 0) (tl s) = s := by
  funext n; cases n <;> rfl

theorem cons_zeros : cons false zeros = zeros := by
  funext n; cases n <;> rfl

/-- A configuration: state, left side, scanned symbol, right side. -/
structure SC where
  q : Fin 5
  l : Side
  h : Bool
  r : Side

def stepS (M : TM 5) (c : SC) : Option SC :=
  match M.trans c.q c.h with
  | (_, _, none) => none
  | (w, true, some q') => some ⟨q', cons w c.l, c.r 0, tl c.r⟩
  | (w, false, some q') => some ⟨q', tl c.l, c.l 0, cons w c.r⟩

def runS (M : TM 5) (c : SC) : ℕ → Option SC
  | 0 => some c
  | t + 1 => (runS M c t).bind (stepS M)

/-- `c` is the configuration `s` seen from the head. -/
def Rep (c : Config 5) (s : SC) : Prop :=
  c.state = s.q ∧ c.tape c.head = s.h ∧ (∀ n : ℕ, c.tape (c.head - 1 - n) = s.l n) ∧
    (∀ n : ℕ, c.tape (c.head + 1 + n) = s.r n)

theorem rep_step (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s) :
    (step M c = none ∧ stepS M s = none) ∨
      ∃ c' s', step M c = some c' ∧ stepS M s = some s' ∧ Rep c' s' := by
  obtain ⟨hq, hh, hl, hrr⟩ := hr
  have hb : c.tape c.head = s.h := hh
  unfold step stepS
  rw [hq, hb]
  generalize M.trans s.q s.h = x
  obtain ⟨w, d, o⟩ := x
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some q' =>
    right
    cases d
    · refine ⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show Function.update c.tape c.head w (c.head - 1) = s.l 0
        rw [Function.update_apply, if_neg (by omega)]
        have := hl 0; simpa using this
      · intro n
        show Function.update c.tape c.head w (c.head - 1 - 1 - n) = s.l (n + 1)
        rw [Function.update_apply, if_neg (by omega)]
        have := hl (n + 1)
        rw [show c.head - 1 - ((n + 1 : ℕ) : ℤ) = c.head - 1 - 1 - n by omega] at this
        exact this
      · intro n
        show Function.update c.tape c.head w (c.head - 1 + 1 + n) = cons w s.r n
        rw [Function.update_apply]
        cases n with
        | zero => rw [if_pos (by omega)]; rfl
        | succ n =>
          rw [if_neg (by omega)]
          have := hrr n
          rw [show c.head - 1 + 1 + ((n + 1 : ℕ) : ℤ) = c.head + 1 + n by omega]
          exact this
    · refine ⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show Function.update c.tape c.head w (c.head + 1) = s.r 0
        rw [Function.update_apply, if_neg (by omega)]
        have := hrr 0; simpa using this
      · intro n
        show Function.update c.tape c.head w (c.head + 1 - 1 - n) = cons w s.l n
        rw [Function.update_apply]
        cases n with
        | zero => rw [if_pos (by omega)]; rfl
        | succ n =>
          rw [if_neg (by omega)]
          have := hl n
          rw [show c.head + 1 - 1 - ((n + 1 : ℕ) : ℤ) = c.head - 1 - n by omega]
          exact this
      · intro n
        show Function.update c.tape c.head w (c.head + 1 + 1 + n) = s.r (n + 1)
        rw [Function.update_apply, if_neg (by omega)]
        have := hrr (n + 1)
        rw [show c.head + 1 + ((n + 1 : ℕ) : ℤ) = c.head + 1 + 1 + n by omega] at this
        exact this

theorem rep_run (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s) : ∀ t : ℕ,
    (run M c t = none ∧ runS M s t = none) ∨
      ∃ c' s', run M c t = some c' ∧ runS M s t = some s' ∧ Rep c' s' := by
  intro t
  induction t with
  | zero => exact Or.inr ⟨c, s, rfl, rfl, hr⟩
  | succ t ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨c', s', h1, h2, h3⟩
    · left; constructor
      · show (run M c t).bind (step M) = none; rw [h1]; rfl
      · show (runS M s t).bind (stepS M) = none; rw [h2]; rfl
    · rcases rep_step M c' s' h3 with ⟨g1, g2⟩ | ⟨c'', s'', g1, g2, g3⟩
      · left; constructor
        · show (run M c t).bind (step M) = none; rw [h1]; exact g1
        · show (runS M s t).bind (stepS M) = none; rw [h2]; exact g2
      · right; refine ⟨c'', s'', ?_, ?_, g3⟩
        · show (run M c t).bind (step M) = _; rw [h1]; exact g1
        · show (runS M s t).bind (stepS M) = _; rw [h2]; exact g2

/-- Non-halting transfers from the half-tape model. -/
theorem nonhalt_of_S (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s)
    (h : ∀ t, runS M s t ≠ none) : ∀ t, run M c t ≠ none := by
  intro t ht
  rcases rep_run M c s hr t with ⟨_, h2⟩ | ⟨c', s', h1, _, _⟩
  · exact h t h2
  · rw [h1] at ht; exact Option.some_ne_none _ ht

theorem rep_init : Rep (init (n := 5) (by omega)) ⟨0, zeros, false, zeros⟩ :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Reachability -/

/-- `Reach M s s'`: `s'` is reached from `s` in some number of steps. -/
def Reach (M : TM 5) (s s' : SC) : Prop := ∃ n, runS M s n = some s'
/-- `Prog M s s'`: reached in at least one step. -/
def Prog (M : TM 5) (s s' : SC) : Prop := ∃ n, 0 < n ∧ runS M s n = some s'

theorem runS_trans (M : TM 5) (c d : SC) (a : ℕ) (h : runS M c a = some d) :
    ∀ b : ℕ, runS M c (a + b) = runS M d b := by
  intro b
  induction b with
  | zero => exact h
  | succ b ih =>
    show (runS M c (a + b)).bind (stepS M) = (runS M d b).bind (stepS M)
    rw [ih]

theorem runS_none (M : TM 5) (c : SC) (s : ℕ) (h : runS M c s = none) :
    ∀ m : ℕ, runS M c (s + m) = none := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    show (runS M c (s + m)).bind (stepS M) = none
    rw [ih]; rfl

theorem Reach.refl (M : TM 5) (s : SC) : Reach M s s := ⟨0, rfl⟩

theorem Reach.trans {M : TM 5} {a b c : SC} (h1 : Reach M a b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Reach.step {M : TM 5} {a b c : SC} (h1 : stepS M a = some b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨1 + m, by rw [runS_trans M a b 1 h1 m]; exact hm⟩

theorem Reach.of_eq {M : TM 5} {a b : SC} (h : a = b) : Reach M a b := h ▸ Reach.refl M a

theorem Prog.step {M : TM 5} {a b c : SC} (h1 : stepS M a = some b) (h2 : Reach M b c) : Prog M a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨1 + m, by omega, by rw [runS_trans M a b 1 h1 m]; exact hm⟩

theorem Prog.trans_reach {M : TM 5} {a b c : SC} (h1 : Prog M a b) (h2 : Reach M b c) : Prog M a c := by
  obtain ⟨n, hn0, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by omega, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Reach.trans_prog {M : TM 5} {a b c : SC} (h1 : Reach M a b) (h2 : Prog M b c) : Prog M a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm0, hm⟩ := h2
  exact ⟨n + m, by omega, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Prog.reach {M : TM 5} {a b : SC} (h : Prog M a b) : Reach M a b :=
  let ⟨n, _, hn⟩ := h; ⟨n, hn⟩

/-- A configuration that always makes progress to another such configuration never halts. -/
theorem nonhalt_cond {ι : Type} (M : TM 5) (C : ι → SC) (P : ι → Prop)
    (hP : ∀ i, P i → ∃ j, Prog M (C i) (C j) ∧ P j) :
    ∀ t i, P i → runS M (C i) t ≠ none := by
  intro t
  refine Nat.strongRecOn t ?_
  intro t ih
  intro i hi ht
  obtain ⟨j, ⟨n, hn0, hn⟩, hj⟩ := hP i hi
  by_cases htn : t < n
  · have := runS_none M (C i) t ht (n - t)
    rw [show t + (n - t) = n by omega, hn] at this
    exact Option.some_ne_none _ this
  · have := runS_trans M (C i) (C j) n hn (t - n)
    rw [show n + (t - n) = t by omega, ht] at this
    exact ih (t - n) (by omega) j hj this.symm

theorem nonhalt_of_reach {M : TM 5} {a b : SC} (h : Reach M a b) (hb : ∀ t, runS M b t ≠ none) :
    ∀ t, runS M a t ≠ none := by
  obtain ⟨n, hn⟩ := h
  intro t ht
  by_cases htn : t < n
  · have := runS_none M a t ht (n - t)
    rw [show t + (n - t) = n by omega, hn] at this
    exact Option.some_ne_none _ this
  · have := runS_trans M a b n hn (t - n)
    rw [show n + (t - n) = t by omega, ht] at this
    exact hb (t - n) this.symm

/-! ### Skelet #17: tape notation -/

def M : TM 5 := BB5.skelet17

def app : List Bool → Side → Side
  | [], s => s
  | x :: xs, s => cons x (app xs s)

def rep (xs : List Bool) : ℕ → Side → Side
  | 0, s => s
  | n + 1, s => app xs (rep xs n s)

theorem rep_shift (xs : List Bool) (n : ℕ) (s : Side) :
    rep xs n (app xs s) = rep xs (n + 1) s := by
  induction n with
  | zero => rfl
  | succ n ih => show app xs (rep xs n (app xs s)) = _; rw [ih]; rfl

theorem rep_add (xs : List Bool) (m n : ℕ) (s : Side) :
    rep xs m (rep xs n s) = rep xs (m + n) s := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; show app xs (rep xs m _) = _; rw [ih]; rfl

/-- Head on the first cell of `r`. -/
def rt (q : Fin 5) (l r : Side) : SC := ⟨q, l, r 0, tl r⟩
/-- Head on the first cell of `l`. -/
def lt (q : Fin 5) (l r : Side) : SC := ⟨q, tl l, l 0, r⟩

/-- busycoq `lowerL'`. -/
def LL' : List ℕ → Side
  | [] => zeros
  | x :: xs => cons true (rep [false, true] x (LL' xs))

/-- busycoq `lowerL`. -/
def LL : List ℕ → Side
  | [] => zeros
  | x :: xs => rep [false, true] x (LL' xs)

/-- busycoq `lowerR'`. -/
def RR' : List ℕ → Side
  | [] => zeros
  | x :: xs => cons true (rep [true, false] x (RR' xs))

/-- busycoq `lower xs`: state `C`, head on the cell next to the left side. -/
def lowerC (xs : List ℕ) : SC := lt 2 (LL xs) zeros

theorem Prog.trans {M : TM 5} {a b c : SC} (h1 : Prog M a b) (h2 : Prog M b c) : Prog M a c :=
  Prog.trans_reach h1 h2.reach

/-! ### Level 1 -/

theorem goright_10 (n : ℕ) : ∀ l r : Side,
    Reach M (rt 1 l (rep [true, false] n r)) (rt 1 (rep [false, true] n l) r) := by
  induction n with
  | zero => intro l r; exact Reach.refl _ _
  | succ n ih =>
    intro l r
    refine Reach.step rfl (Reach.step rfl ?_)
    refine Reach.trans (ih (app [false, true] l) r) ?_
    rw [rep_shift]; exact Reach.refl _ _

theorem goleft_even10' (m : ℕ) : ∀ l r : Side,
    Reach M (lt 2 (rep [false, true] (m + m) l) r) (lt 2 l (rep [true, false] (m + m) r)) := by
  induction m with
  | zero => intro l r; exact Reach.refl _ _
  | succ m ih =>
    intro l r
    rw [show m + 1 + (m + 1) = m + m + 1 + 1 by omega]
    iterate 4 refine Reach.step rfl ?_
    refine Reach.trans (ih l (app [true, false] (app [true, false] r))) ?_
    rw [rep_shift, rep_shift]; exact Reach.refl _ _

theorem goleft_even10 (n : ℕ) (hn : Even n) (l r : Side) :
    Reach M (lt 2 (rep [false, true] n l) r) (lt 2 l (rep [true, false] n r)) := by
  obtain ⟨m, rfl⟩ := hn; exact goleft_even10' m l r

theorem goleft_odd10 (n : ℕ) (hn : Even n) (l r : Side) :
    Prog M (lt 2 (rep [false, true] (n + 1) (cons true l)) r)
      (rt 1 (rep [false, true] n (app [true, false, true] l)) r) := by
  rw [← rep_shift]
  refine Reach.trans_prog (goleft_even10 n hn _ r) ?_
  refine Prog.step rfl ?_
  iterate 4 refine Reach.step rfl ?_
  exact goright_10 n _ r

/-! ### Level 2: lists of exponents -/

theorem goright_nonzero_step (xs : List ℕ) (x y : ℕ) (ys : List ℕ) :
    Reach M (rt 1 (LL (y :: ys)) (RR' ((x + 1) :: xs)))
      (rt 1 (LL (x :: (y + 1) :: ys)) (RR' xs)) := by
  iterate 3 refine Reach.step rfl ?_
  exact goright_10 x _ _

theorem goright_nonzero_steps (xs : List ℕ) (hxs : ∀ a ∈ xs, a ≠ 0) :
    ∀ (x y : ℕ) (ys zs : List ℕ),
    Reach M (rt 1 (LL (y :: ys)) (RR' (xs ++ (x + 1) :: zs)))
      (rt 1 (LL (x :: xs.reverse ++ (y + 1) :: ys)) (RR' zs)) := by
  induction xs with
  | nil => intro x y ys zs; exact goright_nonzero_step zs x y ys
  | cons a xs ih =>
    intro x y ys zs
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := hxs a (by simp); omega⟩
    refine Reach.trans (goright_nonzero_step (xs ++ (x + 1) :: zs) a y ys) ?_
    refine Reach.trans (ih (fun b hb => hxs b (by simp [hb])) x a ((y + 1) :: ys) zs) ?_
    rw [show x :: ((a + 1) :: xs).reverse ++ (y + 1) :: ys
        = x :: xs.reverse ++ (a + 1) :: (y + 1) :: ys by simp]
    exact Reach.refl _ _

theorem goleft_even (xs : List ℕ) (hxs : ∀ a ∈ xs, Even a) :
    ∀ (l : List ℕ) (r : List ℕ), l ≠ [] →
    Reach M (lt 2 (LL (xs ++ l)) (RR' r)) (lt 2 (LL l) (RR' (xs.reverse ++ r))) := by
  induction xs with
  | nil => intro l r _; exact Reach.refl _ _
  | cons x xs ih =>
    intro l r hl
    have hx : Even x := hxs x (by simp)
    obtain ⟨z, zs, hz⟩ : ∃ z zs, xs ++ l = z :: zs := by
      cases xs with
      | nil => cases l with
        | nil => exact absurd rfl hl
        | cons z zs => exact ⟨z, zs, rfl⟩
      | cons z zs => exact ⟨z, zs ++ l, rfl⟩
    have e1 : LL ((x :: xs) ++ l) = rep [false, true] x (cons true (LL (xs ++ l))) := by
      rw [List.cons_append, hz]; rfl
    rw [e1]
    refine Reach.trans (goleft_even10 x hx _ _) ?_
    refine Reach.step rfl ?_
    refine Reach.trans (ih (fun b hb => hxs b (by simp [hb])) l (x :: r) hl) ?_
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Reach.refl _ _

/-- `B0 → 0LC` onto a blank right side. -/
theorem B0_C (L : Side) : Reach M (rt 1 L zeros) (lt 2 L zeros) := by
  have h : stepS M (rt 1 L zeros) = some (lt 2 L zeros) := by
    show some (⟨2, tl L, L 0, cons false zeros⟩ : SC) = _
    rw [cons_zeros]; rfl
  exact Reach.step h (Reach.refl _ _)

theorem odd_pred (y : ℕ) (hy : Odd y) : ∃ y', y = y' + 1 ∧ Even y' := by
  obtain ⟨k, rfl⟩ := hy; exact ⟨k + k, by omega, ⟨k, rfl⟩⟩

theorem even_pred (x : ℕ) (hx : Even (x + 1)) : ¬ Even x := by
  rw [Nat.even_add_one] at hx; exact hx

theorem increment_S_even (x : ℕ) (xs : List ℕ) (y z : ℕ) (zs : List ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hx : Even (x + 1)) (hy : Odd y) :
    Prog M (lowerC ((x + 1) :: xs ++ y :: z :: zs)) (lowerC (x :: xs ++ y :: (z + 1) :: zs)) := by
  obtain ⟨y', rfl, hy'⟩ := odd_pred y hy
  have h1 := goleft_even ((x + 1) :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact hx
    · exact hev a ha) ((y' + 1) :: z :: zs) [] (by simp)
  refine Reach.trans_prog h1 ?_
  refine Prog.trans_reach (goleft_odd10 y' hy' (LL (z :: zs)) _) ?_
  have h2 := goright_nonzero_steps xs.reverse (by simpa using hnz) x y' ((z + 1) :: zs) []
  simp only [List.reverse_reverse] at h2
  rw [show ((x + 1) :: xs).reverse ++ [] = xs.reverse ++ [x + 1] by simp]
  exact Reach.trans h2 (B0_C _)

/-- From `lowerC (0 :: r :: rs)`, one step `C1 → 1LC`. -/
theorem C1_step (r : ℕ) (rs : List ℕ) :
    stepS M (lowerC (0 :: r :: rs)) = some (lt 2 (LL (r :: rs)) (RR' [0])) := rfl

/-- `B1 → 1RE`, `E0 → 0RB`, `B0 → 0LC` on the right end `1 0^∞`. -/
theorem end3 (L : Side) : Reach M (rt 1 L (RR' [0])) (lt 2 (cons false (cons true L)) zeros) := by
  refine Reach.step rfl (Reach.step rfl ?_)
  have h : stepS M ⟨1, cons false (cons true L), false, zeros⟩ =
      some (lt 2 (cons false (cons true L)) zeros) := by
    show some (⟨2, cons true L, false, cons false zeros⟩ : SC) = _
    rw [cons_zeros]; rfl
  exact Reach.step h (Reach.refl _ _)

theorem goright_nonzero (xs : List ℕ) (hxs : ∀ a ∈ xs, a ≠ 0) (x x' y : ℕ) (ys : List ℕ) :
    Reach M (rt 1 (LL (y :: ys)) (rep [true, false] x (RR' (xs ++ [x' + 1]))))
      (rt 1 (LL (x' :: xs.reverse ++ (x + y + 1) :: ys)) zeros) := by
  refine Reach.trans (goright_10 x _ _) ?_
  have e : rep [false, true] x (LL (y :: ys)) = LL ((x + y) :: ys) := rep_add _ _ _ _
  rw [e]
  exact goright_nonzero_steps xs hxs x' (x + y) ys []

theorem increment_O_even (x : ℕ) (xs : List ℕ) (y z : ℕ) (zs : List ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hx : Even (x + 1)) (hy : Odd y) :
    Prog M (lowerC (0 :: (x + 1) :: xs ++ y :: z :: zs))
      (lowerC ((x + 1) :: xs ++ y :: (z + 1) :: zs)) := by
  obtain ⟨y', rfl, hy'⟩ := odd_pred y hy
  refine Prog.step (C1_step _ _) ?_
  have h1 := goleft_even ((x + 1) :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact hx
    · exact hev a ha) ((y' + 1) :: z :: zs) [0] (by simp)
  refine Reach.trans h1 ?_
  refine Reach.trans (goleft_odd10 y' hy' (LL (z :: zs)) _).reach ?_
  have h2 := goright_nonzero_steps xs.reverse (by simpa using hnz) x y' ((z + 1) :: zs) [0]
  simp only [List.reverse_reverse] at h2
  rw [show ((x + 1) :: xs).reverse ++ [0] = xs.reverse ++ (x + 1) :: [0] by simp]
  exact Reach.trans h2 (end3 _)

theorem increment_S_odd (x y : ℕ) (xs : List ℕ) (hx : Odd (x + 1)) :
    Prog M (lowerC ((x + 1) :: y :: xs)) (lowerC (x :: (y + 1) :: xs)) := by
  have hx' : Even x := by rw [Nat.odd_add_one, Nat.not_odd_iff_even] at hx; exact hx
  exact Prog.trans_reach (goleft_odd10 x hx' (LL (y :: xs)) zeros) (B0_C _)

theorem increment_O_odd (x y : ℕ) (xs : List ℕ) (hx : Odd (x + 1)) :
    Prog M (lowerC (0 :: (x + 1) :: y :: xs)) (lowerC ((x + 1) :: (y + 1) :: xs)) := by
  have hx' : Even x := by rw [Nat.odd_add_one, Nat.not_odd_iff_even] at hx; exact hx
  refine Prog.step (C1_step _ _) ?_
  exact Reach.trans (goleft_odd10 x hx' (LL (y :: xs)) _).reach (end3 _)

/-- The fixed 17-step excursion used by the overflow rule. -/
theorem overflow_core (R : Side) :
    Prog M (lt 2 (app [false, true] zeros) R) (rt 1 (LL [1, 1, 0, 0]) R) := by
  refine Prog.step rfl ?_
  iterate 16 refine Reach.step rfl ?_
  exact Reach.refl _ _

theorem overflow_S (x : ℕ) (xs : List ℕ) (y : ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hx : Even (x + 1)) (hy : Odd y) :
    Prog M (lowerC ((x + 1) :: xs ++ [y])) (lowerC (x :: xs ++ [y + 1, 1, 0, 0])) := by
  obtain ⟨y', rfl, hy'⟩ := odd_pred y hy
  have h1 := goleft_even ((x + 1) :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact hx
    · exact hev a ha) [y' + 1] [] (by simp)
  refine Reach.trans_prog h1 ?_
  rw [show ((x + 1) :: xs).reverse ++ [] = xs.reverse ++ [x + 1] by simp]
  have e : LL [y' + 1] = rep [false, true] y' (app [false, true] zeros) := by
    show rep [false, true] (y' + 1) zeros = _; rw [rep_shift]
  rw [e]
  refine Reach.trans_prog (goleft_even10 y' hy' _ _) ?_
  refine Prog.trans_reach (overflow_core _) ?_
  have h2 := goright_nonzero xs.reverse (by simpa using hnz) y' x 1 [1, 0, 0]
  simp only [List.reverse_reverse] at h2
  rw [show y' + 1 + 1 = y' + 1 + 1 from rfl]
  refine Reach.trans h2 ?_
  exact B0_C _

theorem overflow_O (xs : List ℕ) (y : ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hy : Odd y) :
    Prog M (lowerC (0 :: xs ++ [y])) (lowerC (xs ++ [y + 1, 1, 0, 0])) := by
  obtain ⟨y', rfl, hy'⟩ := odd_pred y hy
  have h1 := goleft_even (0 :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact ⟨0, rfl⟩
    · exact hev a ha) [y' + 1] [] (by simp)
  refine Reach.trans_prog h1 ?_
  have e : LL [y' + 1] = rep [false, true] y' (app [false, true] zeros) := by
    show rep [false, true] (y' + 1) zeros = _; rw [rep_shift]
  rw [e]
  refine Reach.trans_prog (goleft_even10 y' hy' _ _) ?_
  refine Prog.trans_reach (overflow_core _) ?_
  have e2 : ∀ L : Side, rep [false, true] y' (LL [1, 1, 0, 0]) = LL [y' + 1, 1, 0, 0] := by
    intro _; exact rep_add _ _ _ _
  cases xs with
  | nil =>
    refine Reach.trans (goright_10 y' _ _) ?_
    rw [e2 zeros]
    exact end3 _
  | cons x0 xs1 =>
    obtain ⟨x0, rfl⟩ : ∃ a, x0 = a + 1 := ⟨x0 - 1, by have := hnz x0 (by simp); omega⟩
    rw [show (0 :: (x0 + 1) :: xs1).reverse ++ [] = xs1.reverse ++ (x0 + 1) :: [0] by simp]
    refine Reach.trans (goright_10 y' _ _) ?_
    rw [e2 zeros]
    have h2 := goright_nonzero_steps xs1.reverse
      (by intro a ha; exact hnz a (by simp at ha; simp [ha])) x0 (y' + 1) [1, 0, 0] [0]
    simp only [List.reverse_reverse] at h2
    exact Reach.trans h2 (end3 _)

theorem zero_S (x : ℕ) (xs : List ℕ) (y : ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hx : Even (x + 1)) (hy : Even y) :
    Prog M (lowerC ((x + 1) :: xs ++ [y])) (lowerC (x :: xs ++ [y + 1, 0, 0])) := by
  have h1 := goleft_even ((x + 1) :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact hx
    · exact hev a ha) [y] [] (by simp)
  refine Reach.trans_prog h1 ?_
  rw [show ((x + 1) :: xs).reverse ++ [] = xs.reverse ++ (x + 1) :: [] by simp]
  refine Reach.trans_prog (goleft_even10 y hy zeros _) ?_
  refine Prog.step rfl ?_
  iterate 2 refine Reach.step rfl ?_
  refine Reach.trans (goright_10 y _ _) ?_
  have h2 := goright_nonzero_steps xs.reverse (by simpa using hnz) x y [0, 0] []
  simp only [List.reverse_reverse] at h2
  exact Reach.trans h2 (B0_C _)

theorem zero_O (xs : List ℕ) (y : ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hy : Even y) :
    Prog M (lowerC (0 :: xs ++ [y])) (lowerC (xs ++ [y + 1, 0, 0])) := by
  have h1 := goleft_even (0 :: xs) (by
    intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
    · exact ⟨0, rfl⟩
    · exact hev a ha) [y] [] (by simp)
  refine Reach.trans_prog h1 ?_
  refine Reach.trans_prog (goleft_even10 y hy zeros _) ?_
  refine Prog.step rfl ?_
  iterate 2 refine Reach.step rfl ?_
  refine Reach.trans (goright_10 y _ _) ?_
  cases xs with
  | nil => exact end3 _
  | cons x0 xs1 =>
    obtain ⟨x0, rfl⟩ : ∃ a, x0 = a + 1 := ⟨x0 - 1, by have := hnz x0 (by simp); omega⟩
    rw [show (0 :: (x0 + 1) :: xs1).reverse ++ [] = xs1.reverse ++ (x0 + 1) :: [0] by simp]
    have h2 := goright_nonzero_steps xs1.reverse
      (by intro a ha; exact hnz a (by simp at ha; simp [ha])) x0 y [0, 0] [0]
    simp only [List.reverse_reverse] at h2
    exact Reach.trans h2 (end3 _)

/-! ### Bridge from the abstract rules to the machine -/

open BB5.Skelet17Rules in
theorem tryHalve_inv {u t : State} (h : TryHalve u t) :
    (∃ a as, u = (0, a :: as) ∧ t = (a + 1, as)) ∨ (∃ x, u.1 = x + 1 ∧ t = u) := by
  cases h with
  | halve a as => exact Or.inl ⟨a, as, rfl, rfl⟩
  | keep x xs => exact Or.inr ⟨x, rfl, rfl⟩

open BB5.Skelet17Rules in
theorem zero_inv {u v : State} (h : Zero u v) :
    ∃ x xs y, u = (x + 1, xs ++ [y]) ∧ v = (x, xs ++ [y + 1, 0, 0]) ∧
      (∀ a ∈ xs, a ≠ 0) ∧ (∀ a ∈ xs, Even a) ∧ Even x ∧ Even y := by
  cases h with
  | intro x xs y h1 h2 h3 h4 => exact ⟨x, xs, y, rfl, rfl, h1, h2, h3, h4⟩

/-- The machine configuration encoded by an abstract state `(x + 1, xs)`. -/
def conf (s : BB5.Skelet17Rules.State) : SC := lowerC ((s.1 - 1) :: s.2)

/-- `lower (0 :: xs ++ y :: z :: zs) →⁺ lower (xs ++ y :: (z+1) :: zs)` (busycoq `increment_O`). -/
theorem increment_O (xs : List ℕ) (y z : ℕ) (zs : List ℕ)
    (hnz : ∀ a ∈ xs, a ≠ 0) (hev : ∀ a ∈ xs, Even a) (hy : Odd y) :
    Prog M (lowerC (0 :: xs ++ y :: z :: zs)) (lowerC (xs ++ y :: (z + 1) :: zs)) := by
  cases xs with
  | nil =>
    obtain ⟨y', rfl, _⟩ := odd_pred y hy
    exact increment_O_odd y' z zs hy
  | cons a xs =>
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := hnz a (by simp); omega⟩
    exact increment_O_even a xs y z zs (fun b hb => hnz b (by simp [hb]))
      (fun b hb => hev b (by simp [hb])) (hev _ (by simp)) hy

open BB5.Skelet17Rules in
theorem step_prog (s t : State) (h : Step s t) : Prog M (conf s) (conf t) := by
  rcases h with ⟨u, hI, hT⟩ | ⟨u, hZ, hT⟩ | ⟨u, v, hO, hZ, hT⟩
  · cases hI with
    | even x xs y z zs hx hnz hev hy =>
      rcases tryHalve_inv hT with ⟨a, as, hu, rfl⟩ | ⟨x', hx', rfl⟩
      · obtain ⟨rfl, hl⟩ := Prod.mk.inj hu
        have := increment_O xs y z zs hnz hev hy
        rw [hl] at this
        exact this
      · simp only at hx'
        subst hx'
        exact increment_S_even x' xs y z zs hnz hev hx hy
    | odd x y xs hx =>
      rcases tryHalve_inv hT with ⟨a, as, hu, rfl⟩ | ⟨x', hx', rfl⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hu
        exact absurd hx (by decide)
      · simp only at hx'
        subst hx'
        exact increment_S_odd x' y xs hx
  · obtain ⟨x, xs, y, rfl, rfl, hnz, hev, hx, hy⟩ := zero_inv hZ
    rcases tryHalve_inv hT with ⟨a, as, hu, rfl⟩ | ⟨x', hx', rfl⟩
    · obtain ⟨rfl, hl⟩ := Prod.mk.inj hu
      have := zero_O xs y hnz hev hy
      rw [hl] at this
      exact this
    · simp only at hx'
      subst hx'
      exact zero_S x' xs y hnz hev hx hy
  · cases hO with
    | intro x xs y hnz hev hx hy =>
      obtain ⟨x2, xs2, y2, hu, rfl, hnz2, hev2, hx2, hy2⟩ := zero_inv hZ
      obtain ⟨hx12, hl⟩ := Prod.mk.inj hu
      have hx12' : x = x2 := by omega
      subst hx12'
      have hl' : (xs ++ [y + 1]) ++ [0] = xs2 ++ [y2] := by simpa using hl
      obtain ⟨rfl, h0⟩ := List.append_inj' hl' rfl
      obtain rfl : y2 = 0 := (List.singleton_inj.mp h0).symm
      have e : xs ++ [y + 1] ++ [0 + 1, 0, 0] = xs ++ [y + 1, 1, 0, 0] := by simp
      rw [e] at hT
      rcases tryHalve_inv hT with ⟨a, as, hu, rfl⟩ | ⟨x', hx', rfl⟩
      · obtain ⟨rfl, hl⟩ := Prod.mk.inj hu
        have := overflow_O xs y hnz hev hy
        rw [hl] at this
        exact this
      · simp only at hx'
        subst hx'
        exact overflow_S x' xs y hnz hev hx hy

theorem SC.ext_fun {a b : SC} (hq : a.q = b.q) (hl : ∀ n, a.l n = b.l n) (hh : a.h = b.h)
    (hr : ∀ n, a.r n = b.r n) : a = b := by
  obtain ⟨q, l, h, r⟩ := a
  obtain ⟨q', l', h', r'⟩ := b
  simp only at hq hl hh hr
  subst hq hh
  rw [show l = l' from funext hl, show r = r' from funext hr]

set_option maxRecDepth 100000 in
/-- From the blank tape, 205 steps reach `lower [0, 4, 2, 0]`. -/
theorem start : Reach M ⟨0, zeros, false, zeros⟩ (lowerC [0, 4, 2, 0]) := by
  iterate 205 refine Reach.step rfl ?_
  refine Reach.of_eq (SC.ext_fun rfl ?_ rfl ?_)
  · intro n
    iterate 40 (rcases n with _ | n; · rfl)
    rfl
  · intro n
    iterate 40 (rcases n with _ | n; · rfl)
    rfl

theorem nonhalt : ∀ t, runS M ⟨0, zeros, false, zeros⟩ t ≠ none := by
  obtain ⟨f, hf0, hf⟩ := BB5.skelet17_rules_run_forever
  refine nonhalt_of_reach start ?_
  intro t
  have h := nonhalt_cond M (fun n => conf (f n)) (fun _ => True)
    (fun n _ => ⟨n + 1, step_prog _ _ (hf n), trivial⟩) t 0 trivial
  rw [hf0] at h
  exact h

end Sk17Proof

/-- Skelet #17 does not halt from the all-zero tape (given the abstract-system lemma). -/
theorem solution :
    ∀ t : ℕ, FCP.BusyBeaver.run BB5.skelet17 (FCP.BusyBeaver.init (by omega)) t ≠ none :=
  Sk17Proof.nonhalt_of_S BB5.skelet17 _ ⟨0, Sk17Proof.zeros, false, Sk17Proof.zeros⟩
    Sk17Proof.rep_init Sk17Proof.nonhalt
