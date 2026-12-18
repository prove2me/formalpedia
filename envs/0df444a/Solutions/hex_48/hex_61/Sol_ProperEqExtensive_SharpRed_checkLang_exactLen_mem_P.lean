-- Prove2me | solution 1 for ProperEqExtensive.SharpRed.checkLang_exactLen_mem_P
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:30:20.826038+00:00
-- url     : https://prove2.me/submissions/1f349ec6-ba10-4557-8d36-f4c33883a304

import Mathlib
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible

set_option autoImplicit false
set_option linter.unusedSectionVars false
open CookPvsNP

namespace SP1

section Gen
variable {K A : Type} [DecidableEq K]

theorem exec_congr {p : StackProg K A} {s t t' : K → List A} {n n' : ℕ}
    (h : p.Exec s t n) (ht : t = t') (hn : n = n') : p.Exec s t' n' := by
  subst ht hn; exact h

def mvAct (src : K) (g : K → A → Option A) (h : K → Option A) (k : K) : StackAct A :=
  if k = src then .pop else
    match h src with
    | some a => match g k a with
      | some b => .push b
      | none => .keep
    | none => .keep

def mv (src : K) (p : A → Bool) (g : K → A → Option A) : StackProg K A :=
  .loop (fun h => (h src).any p) (.act (mvAct src g))

theorem mv_exec (src : K) (p : A → Bool) (g : K → A → Option A) :
    ∀ (l r : List A) (s t : K → List A), s src = l ++ r → (∀ a ∈ l, p a = true) →
      r.head?.any p = false →
      (∀ k, k ≠ src → t k = (l.filterMap (g k)).reverse ++ s k) → t src = r →
      (mv src p g).Exec s t (3 * l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro r s t hs _ hr ht hsrc
    have : t = s := by
      funext k
      by_cases hk : k = src
      · subst hk; rw [hsrc, hs]; rfl
      · rw [ht k hk]; simp
    subst this
    exact StackProg.Exec.loopFalse (by simpa [hs] using hr)
  | cons a l ih =>
    intro r s t hs hl hr ht hsrc
    refine exec_congr (StackProg.Exec.loopTrue
      (t := StackProg.applyAct (mvAct src g) s) ?_ (StackProg.Exec.act _ _)
      (ih r _ t ?_ ?_ hr ?_ hsrc)) rfl ?_
    · simp [hs, hl a (by simp)]
    · simp [StackProg.applyAct, mvAct, hs, StackAct.apply]
    · intro b hb; exact hl b (by simp [hb])
    · intro k hk
      rw [ht k hk]
      simp only [StackProg.applyAct, mvAct, hk, if_false, hs, List.head?_cons]
      rcases hg : g k a with _ | b
      · simp [hg, StackAct.apply, List.filterMap_cons]
      · simp [hg, StackAct.apply, List.filterMap_cons]
    · simp; ring

def pp (a b : K) : StackProg K A :=
  .loop (fun h => (h a).isSome && (h b).isSome)
    (.act (fun _ k => if k = a ∨ k = b then .pop else .keep))

theorem pp_exec (a b : K) (hab : a ≠ b) (x y : A) :
    ∀ (i j : ℕ) (s : K → List A), s a = List.replicate i x → s b = List.replicate j y →
      (pp a b).Exec s (fun k => if k = a then List.replicate (i - j) x
        else if k = b then List.replicate (j - i) y else s k) (3 * min i j + 1) := by
  intro i
  induction i with
  | zero =>
    intro j s ha hb
    refine exec_congr (StackProg.Exec.loopFalse ?_) ?_ (by simp)
    · simp [ha]
    · funext k
      by_cases h1 : k = a
      · subst h1; simp [ha]
      · by_cases h2 : k = b
        · subst h2; simp [hb, h1]
        · simp [h1, h2]
  | succ i ih =>
    intro j s ha hb
    cases j with
    | zero =>
      refine exec_congr (StackProg.Exec.loopFalse ?_) ?_ (by simp)
      · simp [hb]
      · funext k
        by_cases h1 : k = a
        · subst h1; simp [ha]
        · by_cases h2 : k = b
          · subst h2; simp [hb, h1]
          · simp [h1, h2]
    | succ j =>
      refine exec_congr (StackProg.Exec.loopTrue ?_ (StackProg.Exec.act _ _)
        (ih j _ ?_ ?_)) ?_ ?_
      · simp [ha, hb, List.replicate_succ]
      · simp [StackProg.applyAct, ha, StackAct.apply, List.replicate_succ]
      · simp [StackProg.applyAct, hb, StackAct.apply, List.replicate_succ, hab.symm]
      · funext k
        by_cases h1 : k = a
        · subst h1; simp
        · by_cases h2 : k = b
          · subst h2; simp [h1]
          · simp [StackProg.applyAct, h1, h2, StackAct.apply]
      · rw [Nat.succ_min_succ, Nat.succ_eq_add_one]; ring

def act1 (f : K → StackAct A) : StackProg K A := .act (fun _ => f)

theorem act1_exec (f : K → StackAct A) (s t : K → List A)
    (ht : ∀ k, t k = (f k).apply (s k)) : (act1 f).Exec s t 1 := by
  refine exec_congr (StackProg.Exec.act _ s) ?_ rfl
  funext k; rw [ht]; rfl

def skip : StackProg K A := act1 (fun _ => .keep)

theorem skip_exec (s : K → List A) : (skip : StackProg K A).Exec s s 1 :=
  act1_exec _ s s (fun _ => rfl)

def rep : ℕ → StackProg K A → StackProg K A
  | 0, _ => skip
  | k + 1, p => .seq p (rep k p)

end Gen


inductive Stk | inp | tmp | cx | cy | acc | nw | scr | out
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.inp, .tmp, .cx, .cy, .acc, .nw, .scr, .out}, by intro x; cases x <;> simp⟩

def st {A : Type} (i t cx cy ac nw sc ou : List A) : Stk → List A
  | .inp => i | .tmp => t | .cx => cx | .cy => cy | .acc => ac | .nw => nw | .scr => sc
  | .out => ou

section Spec
variable {α β : Type}

abbrev Sy (α β : Type) := Option (α ⊕ β)

def rp (n : ℕ) : List (Sy α β) := List.replicate n none

@[simp] theorem rp_length (n : ℕ) : (rp n : List (Sy α β)).length = n := by simp [rp]

def isL : Sy α β → Bool
  | some (.inl _) => true
  | _ => false

def isR : Sy α β → Bool
  | some (.inr _) => true
  | _ => false

def isSep : Option (Sy α β) → Bool
  | some none => true
  | _ => false

def gCopy : Stk → Sy α β → Option (Sy α β)
  | .scr => some | .nw => some | _ => fun _ => none
def gBack : Stk → Sy α β → Option (Sy α β)
  | .cx => some | _ => fun _ => none
def gAcc : Stk → Sy α β → Option (Sy α β)
  | .acc => some | _ => fun _ => none
def gOut : Stk → Sy α β → Option (Sy α β)
  | .out => some | _ => fun _ => none
def g1 : Stk → Sy α β → Option (Sy α β)
  | .tmp => some | .cx => fun _ => some none | _ => fun _ => none
def g2 : Stk → Sy α β → Option (Sy α β)
  | .tmp => some | .cy => fun _ => some none | _ => fun _ => none

def popAcc : Stk → StackAct (Sy α β) := fun k => match k with | .acc => .pop | _ => .keep
def pushAcc : Stk → StackAct (Sy α β) := fun k => match k with | .acc => .push none | _ => .keep
def sepMove : Stk → StackAct (Sy α β) := fun k => match k with
  | .inp => .pop | .tmp => .push none | _ => .keep

def mulBody : StackProg Stk (Sy α β) :=
  .seq (act1 popAcc) (.seq (mv .cx (fun _ => true) gCopy) (mv .scr (fun _ => true) gBack))

def mulRound : StackProg Stk (Sy α β) :=
  .seq (.loop (fun h => (h .acc).isSome) mulBody) (mv .nw (fun _ => true) gAcc)

def rest (k : ℕ) : StackProg Stk (Sy α β) :=
  .seq (act1 pushAcc) (.seq (rep k mulRound) (.seq (rep k (act1 pushAcc))
    (.seq (pp .cy .acc) (.branch (fun h => (h .cy).isNone && (h .acc).isNone)
      (mv .tmp (fun _ => true) gOut) skip))))

def prog (k : ℕ) : StackProg Stk (Sy α β) :=
  .seq (mv .inp isL g1) (.branch (fun h => isSep (h .inp))
    (.seq (act1 sepMove) (.seq (mv .inp isR g2)
      (.branch (fun h => (h .inp).isNone) (rest k) skip))) skip)

theorem filterMap_some_rp (n : ℕ) :
    (rp n : List (Sy α β)).filterMap (fun a => some a) = rp n := by simp

theorem mulBody_exec (i t cy o : List (Sy α β)) (n a j : ℕ) :
    (mulBody : StackProg Stk (Sy α β)).Exec (st i t (rp n) cy (rp (a + 1)) (rp j) [] o)
      (st i t (rp n) cy (rp a) (rp (j + n)) [] o) (6 * n + 5) := by
  refine exec_congr (StackProg.Exec.seq (act1_exec _ _ (st i t (rp n) cy (rp a) (rp j) [] o) ?_)
    (StackProg.Exec.seq
      (mv_exec .cx (fun _ => true) gCopy (rp n) [] _ (st i t [] cy (rp a) (rp (j + n)) (rp n) o)
        (by simp [st]) (by simp) (by simp) ?_ rfl)
      (mv_exec .scr (fun _ => true) gBack (rp n) [] _ _ (by simp [st]) (by simp) (by simp) ?_ rfl)))
    rfl ?_
  · intro k; cases k <;> simp [st, popAcc, StackAct.apply, rp, List.replicate_succ]
  · intro k hk; cases k <;> simp_all [st, gCopy, rp, List.replicate_append_replicate, Nat.add_comm]
  · intro k hk; cases k <;> simp_all [st, gBack, rp]
  · simp; ring

theorem mulLoop_exec (i t cy o : List (Sy α β)) (n : ℕ) : ∀ a j,
    (StackProg.loop (fun h => (h Stk.acc).isSome) (mulBody : StackProg Stk (Sy α β))).Exec
      (st i t (rp n) cy (rp a) (rp j) [] o)
      (st i t (rp n) cy [] (rp (j + a * n)) [] o) (a * (6 * n + 7) + 1) := by
  intro a
  induction a with
  | zero =>
    intro j
    exact exec_congr (StackProg.Exec.loopFalse (by simp [st, rp])) (by simp [rp]) (by simp)
  | succ a ih =>
    intro j
    refine exec_congr (StackProg.Exec.loopTrue (by simp [st, rp, List.replicate_succ])
      (mulBody_exec i t cy o n a j) (ih (j + n))) ?_ ?_
    · congr 2; ring
    · ring

theorem mulRound_exec (i t cy o : List (Sy α β)) (n a : ℕ) :
    (mulRound : StackProg Stk (Sy α β)).Exec (st i t (rp n) cy (rp a) [] [] o)
      (st i t (rp n) cy (rp (a * n)) [] [] o) (a * (9 * n + 7) + 3) := by
  refine exec_congr (StackProg.Exec.seq (mulLoop_exec i t cy o n a 0)
    (mv_exec .nw (fun _ => true) gAcc (rp (0 + a * n)) [] _ _ (by simp [st]) (by simp) (by simp)
      ?_ rfl)) rfl ?_
  · intro k hk; cases k <;> simp_all [st, gAcc, rp]
  · simp [rp]; ring


theorem repMul_exec (i t cy o : List (Sy α β)) (n : ℕ) : ∀ k a, ∃ c,
    c ≤ (k + 1) * (a * (n + 1) ^ k * (9 * n + 7) + 5) ∧
    (rep k (mulRound : StackProg Stk (Sy α β))).Exec (st i t (rp n) cy (rp a) [] [] o)
      (st i t (rp n) cy (rp (a * n ^ k)) [] [] o) c := by
  intro k
  induction k with
  | zero => intro a; exact ⟨1, by simp, exec_congr (skip_exec _) (by simp) rfl⟩
  | succ k ih =>
    intro a
    obtain ⟨c, hc, he⟩ := ih (a * n)
    refine ⟨_, ?_, StackProg.Exec.seq (mulRound_exec i t cy o n a) (exec_congr he ?_ rfl)⟩
    · have h1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : a * (9 * n + 7) ≤ a * (n + 1) ^ (k + 1) * (9 * n + 7) := by
        calc a * (9 * n + 7) = a * 1 * (9 * n + 7) := by ring
          _ ≤ _ := by gcongr
      have h3 : a * n * (n + 1) ^ k * (9 * n + 7) ≤ a * (n + 1) ^ (k + 1) * (9 * n + 7) := by
        rw [pow_succ]
        calc a * n * (n + 1) ^ k * (9 * n + 7) = a * ((n + 1) ^ k * n) * (9 * n + 7) := by ring
          _ ≤ _ := by gcongr; omega
      have h4 : (k + 1) * (a * n * (n + 1) ^ k * (9 * n + 7) + 5) ≤
          (k + 1) * (a * (n + 1) ^ (k + 1) * (9 * n + 7) + 5) := by gcongr
      nlinarith
    · congr 2; ring

theorem pushK_exec (i t cx cy nw sc o : List (Sy α β)) : ∀ k c,
    (rep k (act1 (pushAcc : Stk → StackAct (Sy α β)))).Exec (st i t cx cy (rp c) nw sc o)
      (st i t cx cy (rp (c + k)) nw sc o) (2 * k + 1) := by
  intro k
  induction k with
  | zero => intro c; exact exec_congr (skip_exec _) (by simp) (by simp)
  | succ k ih =>
    intro c
    refine exec_congr (StackProg.Exec.seq (act1_exec _ _ (st i t cx cy (rp (c + 1)) nw sc o) ?_)
      (ih (c + 1))) ?_ ?_
    · intro j; cases j <;> simp [st, pushAcc, StackAct.apply, rp, List.replicate_succ]
    · congr 2; ring
    · ring

theorem filterMap_const_some {X Y : Type} (l : List X) (b : Y) :
    l.filterMap (fun _ => some b) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

theorem rest_exec (T : List (Sy α β)) (k n m : ℕ) : ∃ c s',
    c ≤ (k + 1) * ((n + 1) ^ k * (9 * n + 7) + 5) + 2 * k + 3 * m + 3 * T.length + 20 ∧
    (rest k : StackProg Stk (Sy α β)).Exec (st [] T (rp n) (rp m) [] [] [] []) s' c ∧
    s' .out = if m = n ^ k + k then T.reverse else [] := by
  obtain ⟨c1, hc1, he1⟩ := repMul_exec [] T (rp m) [] n k 1
  have e0 := act1_exec (pushAcc : Stk → StackAct (Sy α β)) (st [] T (rp n) (rp m) [] [] [] [])
    (st [] T (rp n) (rp m) (rp 1) [] [] []) (by
      intro j; cases j <;> simp [st, pushAcc, StackAct.apply, rp])
  have e2 := pushK_exec [] T (rp n) (rp m) [] [] [] k (1 * n ^ k)
  set c := 1 * n ^ k + k with hc
  simp only [one_mul] at hc1 hc
  have e3 := pp_exec Stk.cy Stk.acc (by decide) (none : Sy α β) none m c
    (st [] T (rp n) (rp m) (rp c) [] [] []) rfl rfl
  have e3' : (pp Stk.cy Stk.acc : StackProg Stk (Sy α β)).Exec
      (st [] T (rp n) (rp m) (rp c) [] [] [])
      (st [] T (rp n) (rp (m - c)) (rp (c - m)) [] [] []) (3 * min m c + 1) := by
    refine exec_congr e3 ?_ rfl
    funext j; cases j <;> simp [st, rp]
  by_cases hm : m = c
  · have e4 := mv_exec Stk.tmp (fun _ => true) gOut T [] (st [] T (rp n) (rp (m - c)) (rp (c - m)) [] [] [])
      (st [] [] (rp n) (rp (m - c)) (rp (c - m)) [] [] T.reverse) (by simp [st]) (by simp) (by simp)
      (by intro j hj; cases j <;> simp_all [st, gOut]) rfl
    refine ⟨_, _, ?_, StackProg.Exec.seq e0 (StackProg.Exec.seq he1 (StackProg.Exec.seq e2
      (StackProg.Exec.seq e3' (StackProg.Exec.branchTrue (by simp [st, rp, hm]) e4)))), ?_⟩
    · have : min m c ≤ m := min_le_left _ _
      omega
    · simp [st, hm, hc]
  · refine ⟨_, _, ?_, StackProg.Exec.seq e0 (StackProg.Exec.seq he1 (StackProg.Exec.seq e2
      (StackProg.Exec.seq e3' (StackProg.Exec.branchFalse ?_ (skip_exec _))))), ?_⟩
    · have : min m c ≤ m := min_le_left _ _
      omega
    · simp only [st, rp]
      rcases Nat.lt_or_gt_of_ne hm with h | h
      · have : c - m ≠ 0 := by omega
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero this
        simp [hq, List.replicate_succ]
      · have : m - c ≠ 0 := by omega
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero this
        simp [hq, List.replicate_succ]
    · simp only [st]; rw [if_neg (by rw [← hc]; exact hm)]


theorem head_dropWhile_any {X : Type} (p : X → Bool) (l : List X) :
    (l.dropWhile p).head?.any p = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · simp_all

def F (k : ℕ) (w : List (Sy α β)) : List (Sy α β) :=
  if isSep (w.dropWhile isL).head? = true ∧ ((w.dropWhile isL).tail.dropWhile isR).isEmpty = true ∧
     ((w.dropWhile isL).tail.takeWhile isR).length = (w.takeWhile isL).length ^ k + k then w else []

def Bd (k N : ℕ) : ℕ := (k + 1) * ((N + 1) ^ k * (9 * N + 7) + 5) + 2 * k + 12 * N + 30

theorem Bd_ge (k N : ℕ) : 12 * N + 30 ≤ Bd k N := by unfold Bd; omega

theorem Bd_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : Bd k a ≤ Bd k b := by
  unfold Bd; gcongr

theorem prog_exec (k : ℕ) (w : List (Sy α β)) : ∃ s c, c ≤ Bd k w.length ∧
    (prog k : StackProg Stk (Sy α β)).Exec (st w [] [] [] [] [] [] []) s c ∧ s .out = F k w := by
  set l1 := w.takeWhile isL with hl1
  set r1 := w.dropWhile isL with hr1
  have hw : l1 ++ r1 = w := List.takeWhile_append_dropWhile
  have e1 := mv_exec Stk.inp isL g1 l1 r1 (st w [] [] [] [] [] [] [])
    (st r1 l1.reverse (rp l1.length) [] [] [] [] []) (by simp [st, hw])
    (fun a ha => List.mem_takeWhile_imp ha) (head_dropWhile_any _ _)
    (by intro j hj; cases j <;> simp_all [st, g1, filterMap_const_some, rp]) rfl
  have hlen : w.length = l1.length + r1.length := by rw [← hw, List.length_append]
  match hr : r1 with
  | none :: r2 =>
    set l2 := r2.takeWhile isR with hl2
    set r3 := r2.dropWhile isR with hr3
    have hw2 : l2 ++ r3 = r2 := List.takeWhile_append_dropWhile
    have e2 := act1_exec (sepMove : Stk → StackAct (Sy α β))
      (st (none :: r2) l1.reverse (rp l1.length) [] [] [] [] [])
      (st r2 (none :: l1.reverse) (rp l1.length) [] [] [] [] [])
      (by intro j; cases j <;> simp [st, sepMove, StackAct.apply])
    have e3 := mv_exec Stk.inp isR g2 l2 r3 (st r2 (none :: l1.reverse) (rp l1.length) [] [] [] [] [])
      (st r3 (l2.reverse ++ none :: l1.reverse) (rp l1.length) (rp l2.length) [] [] [] [])
      (by simp [st, hw2])
      (fun a ha => List.mem_takeWhile_imp ha) (head_dropWhile_any _ _)
      (by intro j hj; cases j <;> simp_all [st, g2, filterMap_const_some, rp]) rfl
    have hlen2 : r2.length = l2.length + r3.length := by rw [← hw2, List.length_append]
    by_cases h3 : r3 = []
    · obtain ⟨c, s', hc, he, hs⟩ := rest_exec (l2.reverse ++ none :: l1.reverse) k l1.length l2.length
      rw [h3] at e3
      refine ⟨s', _, ?_, StackProg.Exec.seq e1 (StackProg.Exec.branchTrue (by simp [st, isSep])
        (StackProg.Exec.seq e2 (StackProg.Exec.seq e3
          (StackProg.Exec.branchTrue (by simp [st]) he)))), ?_⟩
      · have hm : Bd k l1.length ≤ Bd k w.length := Bd_mono k (by omega)
        simp only [List.length_append, List.length_reverse, List.length_cons] at hc
        have hm2 : (k + 1) * ((l1.length + 1) ^ k * (9 * l1.length + 7) + 5) ≤
            (k + 1) * ((w.length + 1) ^ k * (9 * w.length + 7) + 5) := by
          have : l1.length ≤ w.length := by omega
          gcongr
        unfold Bd
        simp only [List.length_cons] at hlen
        omega
      · rw [hs]
        have hT : (l2.reverse ++ none :: l1.reverse).reverse = w := by
          rw [← hw, ← hw2, h3]; simp
        rw [hT]
        unfold F
        simp [isSep, ← hr1, ← hr3, h3, ← hl2, ← hl1]
    · refine ⟨_, _, ?_, StackProg.Exec.seq e1 (StackProg.Exec.branchTrue (by simp [st, isSep])
        (StackProg.Exec.seq e2 (StackProg.Exec.seq e3
          (StackProg.Exec.branchFalse ?_ (skip_exec _))))), ?_⟩
      · have := Bd_ge k w.length
        simp only [List.length_cons] at hlen
        omega
      · obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil h3
        simp [st, ht]
      · unfold F
        simp [st, ← hr1, ← hr3, h3]
  | [] =>
    refine ⟨_, _, ?_, StackProg.Exec.seq e1 (StackProg.Exec.branchFalse (by simp [st, isSep])
      (skip_exec _)), ?_⟩
    · have := Bd_ge k w.length
      omega
    · unfold F; simp [st, isSep, ← hr1]
  | some a :: r2 =>
    refine ⟨_, _, ?_, StackProg.Exec.seq e1 (StackProg.Exec.branchFalse (by simp [st, isSep])
      (skip_exec _)), ?_⟩
    · have := Bd_ge k w.length
      omega
    · unfold F; simp [st, isSep, ← hr1]


def enc (x : List α) (y : List β) : List (Sy α β) :=
  x.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)

theorem tw_L (x : List α) (r : List (Sy α β)) (hr : r.head?.any isL = false) :
    (x.map (some ∘ Sum.inl) ++ r).takeWhile isL = x.map (some ∘ Sum.inl) ∧
    (x.map (some ∘ Sum.inl) ++ r).dropWhile isL = r := by
  induction x with
  | nil =>
    constructor
    · cases r with
      | nil => rfl
      | cons a t => simp_all [List.takeWhile_cons]
    · cases r with
      | nil => rfl
      | cons a t => simp_all [List.dropWhile_cons]
  | cons a x ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [List.takeWhile_cons, List.dropWhile_cons, isL, h1, h2]

theorem tw_R (y : List β) :
    (y.map (some ∘ Sum.inr) : List (Sy α β)).takeWhile isR = y.map (some ∘ Sum.inr) ∧
    (y.map (some ∘ Sum.inr) : List (Sy α β)).dropWhile isR = [] := by
  induction y with
  | nil => simp
  | cons a y ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [List.takeWhile_cons, List.dropWhile_cons, isR, h1, h2]

theorem enc_split (x : List α) (y : List β) :
    (enc x y).takeWhile isL = x.map (some ∘ Sum.inl) ∧
    (enc x y).dropWhile isL = none :: y.map (some ∘ Sum.inr) :=
  tw_L x _ (by simp [isL])

theorem F_enc (k : ℕ) (x : List α) (y : List β) :
    F k (enc x y) = if y.length = x.length ^ k + k then enc x y else [] := by
  obtain ⟨h1, h2⟩ := enc_split x y
  obtain ⟨h3, h4⟩ := tw_R (α := α) y
  unfold F
  rw [h1, h2]
  simp [isSep, h3, h4]

theorem enc_inj {x x' : List α} {y y' : List β} (h : enc x y = enc x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := enc_split x y
  obtain ⟨h1', h2'⟩ := enc_split x' y'
  rw [h] at h1 h2
  rw [h1] at h1'
  rw [h2] at h2'
  have i1 : Function.Injective (some ∘ Sum.inl : α → Sy α β) :=
    (Option.some_injective _).comp Sum.inl_injective
  have i2 : Function.Injective (some ∘ Sum.inr : β → Sy α β) :=
    (Option.some_injective _).comp Sum.inr_injective
  exact ⟨(List.map_injective_iff.mpr i1) h1', (List.map_injective_iff.mpr i2) (List.cons_injective h2')⟩

theorem allL (l : List (Sy α β)) (h : ∀ a ∈ l, isL a = true) : ∃ x : List α, l = x.map (some ∘ Sum.inl) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨x, hx⟩ := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    match a, ha with
    | some (Sum.inl s), _ => exact ⟨s :: x, by simp [hx]⟩

theorem allR (l : List (Sy α β)) (h : ∀ a ∈ l, isR a = true) : ∃ y : List β, l = y.map (some ∘ Sum.inr) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨x, hx⟩ := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    match a, ha with
    | some (Sum.inr s), _ => exact ⟨s :: x, by simp [hx]⟩

theorem F_ne (k : ℕ) (w : List (Sy α β)) (h : F k w ≠ []) :
    ∃ x y, w = enc x y ∧ y.length = x.length ^ k + k ∧ F k w = w := by
  unfold F at h
  split_ifs at h with hc
  swap
  · exact absurd rfl h
  obtain ⟨c1, c2, c3⟩ := hc
  have hw : w.takeWhile isL ++ w.dropWhile isL = w := List.takeWhile_append_dropWhile
  match hr : w.dropWhile isL, c1 with
  | none :: r2, _ =>
    rw [hr] at c2 c3 hw
    simp only [List.tail_cons] at c2 c3
    have hw2 : r2.takeWhile isR ++ r2.dropWhile isR = r2 := List.takeWhile_append_dropWhile
    rw [List.isEmpty_iff.mp c2, List.append_nil] at hw2
    obtain ⟨x, hx⟩ := allL (w.takeWhile isL) (fun a ha => List.mem_takeWhile_imp ha)
    obtain ⟨y, hy⟩ := allR (r2.takeWhile isR) (fun a ha => List.mem_takeWhile_imp ha)
    have hwe : w = enc x y := by
      rw [← hw, ← hw2, hx, hy]; rfl
    refine ⟨x, y, hwe, ?_, ?_⟩
    · rw [hx, hy] at c3; simpa using c3
    · rw [hwe, F_enc]
      rw [hx, hy] at c3
      simp only [List.length_map] at c3
      simp [c3]

theorem poly_bound (C d : ℕ) : ∃ K, ∀ N : ℕ, C * (N + 1) ^ d ≤ N ^ K + K := by
  refine ⟨max (d + 1) (C * (C * 2 ^ d + 1) ^ d), fun N => ?_⟩
  by_cases hN : N < C * 2 ^ d
  · have : C * (N + 1) ^ d ≤ C * (C * 2 ^ d + 1) ^ d := by gcongr
    have := le_max_right (d + 1) (C * (C * 2 ^ d + 1) ^ d)
    omega
  · push Not at hN
    rcases Nat.eq_zero_or_pos C with hC | hC
    · simp [hC]
    · have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hN1 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hN
      have a1 : C * (N + 1) ^ d ≤ C * (2 * N) ^ d := by gcongr; omega
      have a2 : C * (2 * N) ^ d = (C * 2 ^ d) * N ^ d := by rw [mul_pow]; ring
      have a3 : (C * 2 ^ d) * N ^ d ≤ N * N ^ d := by gcongr
      have a4 : N * N ^ d = N ^ (d + 1) := by ring
      have a5 : N ^ (d + 1) ≤ N ^ (max (d + 1) (C * (C * 2 ^ d + 1) ^ d)) :=
        Nat.pow_le_pow_right hN1 (le_max_left _ _)
      omega

theorem Bd_le (k N : ℕ) : Bd k N ≤ (30 * k + 60) * (N + 1) ^ (k + 1) := by
  unfold Bd
  have hP : 1 ≤ (N + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hP2 : N + 1 ≤ (N + 1) ^ (k + 1) := by
    calc N + 1 = (N + 1) ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (N + 1) ^ k * (9 * N + 7) ≤ 9 * (N + 1) ^ (k + 1) := by
    rw [pow_succ]; nlinarith [Nat.zero_le ((N + 1) ^ k)]
  have h2 : (k + 1) * ((N + 1) ^ k * (9 * N + 7) + 5) ≤ (k + 1) * (14 * (N + 1) ^ (k + 1)) := by
    gcongr; omega
  nlinarith

end Spec

end SP1

theorem solution {Sym Sym₁ : Type} [Fintype Sym] [Fintype Sym₁]
    (R : List Sym → List Sym₁ → Prop) (k : ℕ)
    (hR : CookPvsNP.checkLang R ∈ CookPvsNP.P (Option (Sym ⊕ Sym₁))) :
    CookPvsNP.checkLang (fun x y => R x y ∧ y.length = x.length ^ k + k) ∈
      CookPvsNP.P (Option (Sym ⊕ Sym₁)) := by
  classical
  obtain ⟨K, hK⟩ := SP1.poly_bound (30 * k + 60) (k + 1)
  refine CookPvsNP.mem_P_of_polyReducible _ _ ⟨SP1.F k, ?_, ?_⟩ hR
  · refine CookPvsNP.stack_program_polytime (SP1.prog k) SP1.Stk.inp SP1.Stk.out (SP1.F k) K
      (fun w => ?_)
    obtain ⟨s, c, hc, he, hs⟩ := SP1.prog_exec k w
    refine ⟨s, c, le_trans hc (le_trans (SP1.Bd_le k _) (hK _)), ?_, hs⟩
    · have hst : (fun j => if j = SP1.Stk.inp then w else []) = SP1.st w [] [] [] [] [] [] [] := by
        funext j; cases j <;> simp [SP1.st]
      rw [hst]; exact he
  · intro w
    constructor
    · rintro ⟨x, y, ⟨hxy, hl⟩, rfl⟩
      have : SP1.F k (SP1.enc x y) = SP1.enc x y := by rw [SP1.F_enc, if_pos hl]
      exact ⟨x, y, hxy, by rw [show x.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr) = SP1.enc x y from rfl, this]⟩
    · rintro ⟨x', y', hxy, he⟩
      have hne : SP1.F k w ≠ [] := by rw [he]; simp
      obtain ⟨x, y, hw, hl, hF⟩ := SP1.F_ne k w hne
      rw [hF, hw] at he
      obtain ⟨rfl, rfl⟩ := SP1.enc_inj he
      exact ⟨x, y, ⟨hxy, hl⟩, hw⟩
