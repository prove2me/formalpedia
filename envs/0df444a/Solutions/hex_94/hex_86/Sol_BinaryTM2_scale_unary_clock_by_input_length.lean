-- Prove2me | solution 1 for BinaryTM2.scale_unary_clock_by_input_length
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:14:11.192863+00:00
-- url     : https://prove2.me/submissions/0aa45801-c51a-4f21-b82e-2be7473025dd

import Mathlib
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

/-! The finite-register stack compiler is specialized from IntConeFPT.lemma_6_prep_writer.
The register alphabet here is Boolean and the conclusions measure ordinary TM2 steps. -/
open Turing Function HMBinPacking

namespace StackVM
noncomputable section

abbrev Word := List Bool
abbrev Mem (R : Type) := R → Word

inductive Cmd (R : Type)
  | put (r : R) (w : Word)
  | drop (r : R)
  | pop1 (r : R) (f : R → Bool → Word)
  | drain (r : R) (f : R → Bool → Word)
  | seq (a b : Cmd R)
  | cond (r : R) (p : Option Bool → Bool) (a b : Cmd R)
  | loop (r : R) (p : Option Bool → Bool) (a : Cmd R)

def popped {R : Type} [DecidableEq R] (s : Mem R) (r : R) (f : R → Bool → Word) : Mem R :=
  match s r with
  | [] => s
  | a :: tl => fun j => if j = r then tl else f j a ++ s j

def drained {R : Type} [DecidableEq R] (s : Mem R) (r : R) (f : R → Bool → Word) : Mem R :=
  fun j => if j = r then [] else (s r).reverse.flatMap (f j) ++ s j

inductive Eval {R : Type} [DecidableEq R] : Cmd R → Mem R → Mem R → ℕ → Prop
  | put (s r w) : Eval (.put r w) s (update s r (w ++ s r)) 1
  | drop (s r) : Eval (.drop r) s (update s r (s r).tail) 1
  | pop1 (s r f) : Eval (.pop1 r f) s (popped s r f) 1
  | drain (s r f) : Eval (.drain r f) s (drained s r f) ((s r).length + 1)
  | seq {a b s t u h k} : Eval a s t h → Eval b t u k → Eval (.seq a b) s u (h + k)
  | yes {r p a b s t h} : p (s r).head? = true → Eval a s t h →
      Eval (.cond r p a b) s t (1 + h)
  | no {r p a b s t h} : p (s r).head? = false → Eval b s t h →
      Eval (.cond r p a b) s t (1 + h)
  | stop {r p a s} : p (s r).head? = false → Eval (.loop r p a) s s 1
  | more {r p a s t u h k} : p (s r).head? = true → Eval a s t h →
      Eval (.loop r p a) t u k → Eval (.loop r p a) s u (1 + h + k)
  | mono {a s t h k} : Eval a s t h → h ≤ k → Eval a s t k

def Pos {R : Type} : Cmd R → Type
  | .seq a b => Pos a ⊕ Pos b
  | .cond _ _ a b => Option (Pos a ⊕ Pos b)
  | .loop _ _ a => Option (Pos a)
  | _ => Unit

instance posFin {R : Type} (c : Cmd R) : Fintype (Pos c) := by
  induction c <;> dsimp [Pos] <;> infer_instance

def entry {R : Type} : (c : Cmd R) → Pos c
  | .seq a _ => .inl (entry a)
  | .loop .. | .cond .. => none
  | .put .. | .drop .. | .pop1 .. | .drain .. => ()

inductive Ins (R Q : Type) where
  | put (r : R) (w : Word) (k : Q)
  | drop (r : R) (k : Q)
  | pop1 (r : R) (f : R → Bool → Word) (k : Q)
  | drain (r : R) (f : R → Bool → Word) (k : Q)
  | branch (r : R) (f : Option Bool → Q)
  | halt

def asm {R PC : Type} : (c : Cmd R) → (Pos c → PC) → PC → Pos c → Ins R PC
  | .put r w, _, k, _ => .put r w k
  | .drop r, _, k, _ => .drop r k
  | .pop1 r f, _, k, _ => .pop1 r f k
  | .drain r f, _, k, _ => .drain r f k
  | .seq a b, g, k, .inl j => asm a (g ∘ Sum.inl) (g (.inr (entry b))) j
  | .seq a b, g, k, .inr j => asm b (g ∘ Sum.inr) k j
  | .cond r p a b, g, _, none =>
      .branch r (fun o => if p o then g (some (.inl (entry a))) else g (some (.inr (entry b))))
  | .cond _ _ a _, g, k, some (.inl i) => asm a (fun i => g (some (.inl i))) k i
  | .cond _ _ _ b, g, k, some (.inr i) => asm b (fun i => g (some (.inr i))) k i
  | .loop r p a, g, k, none => .branch r (fun o => if p o then g (some (entry a)) else k)
  | .loop _ _ a, g, _, some i => asm a (g ∘ some) (g none) i

abbrev Code (R PC : Type) := TM2.Stmt (fun _ : R => Bool) PC (Option Bool)

def pushWord {R PC : Type} [DecidableEq R] (k : R) (w : Word) (q : Code R PC) : Code R PC :=
  w.reverse.foldr (fun s q => .push k (fun _ => s) q) q

lemma pushWord_aux {R PC : Type} [DecidableEq R] (k : R) (w : Word) (q : Code R PC) v (s : Mem R) :
    TM2.stepAux (pushWord k w q) v s = TM2.stepAux q v (update s k (w ++ s k)) := by
  have aux (xs : Word) (s : Mem R) :
      TM2.stepAux (xs.foldr (fun a q => TM2.Stmt.push k (fun _ => a) q) q) v s =
        TM2.stepAux q v (update s k (xs.reverse ++ s k)) := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih =>
        simp only [List.foldr_cons, TM2.stepAux, ih, update_idem, update_self, List.reverse_cons,
          List.append_assoc, List.singleton_append]
  simpa [pushWord] using aux w.reverse s

def pushAll {R PC : Type} [DecidableEq R] (ks : List R) (f : R → Word) (q : Code R PC) :
    Code R PC :=
  ks.foldr (fun k q => pushWord k (f k) q) q

lemma pushAll_aux {R PC : Type} [DecidableEq R] (ks : List R) (f : R → Word) (q : Code R PC) v
    (s : Mem R) (hn : ks.Nodup) :
    TM2.stepAux (pushAll ks f q) v s =
      TM2.stepAux q v (fun i => if i ∈ ks then f i ++ s i else s i) := by
  induction ks generalizing s with
  | nil => simp [pushAll]
  | cons k ks ih =>
      rw [show pushAll (k :: ks) f q = pushWord k (f k) (pushAll ks f q) from rfl, pushWord_aux,
        ih _ (List.nodup_cons.mp hn).2]
      congr 2; funext i
      by_cases he : i = k
      · subst i; simp [(List.nodup_cons.mp hn).1]
      · simp [he]

def stopAt {R PC : Type} (k : PC) : Code R PC :=
  .load (fun _ => none) (.goto (fun _ => k))

def onSym {R PC : Type} (f : Bool → Code R PC) : Code R PC :=
  .branch (fun v => v.getD false) (f true) (f false)

lemma onSym_aux {R PC : Type} [DecidableEq R] (f : Bool → Code R PC) (sym : Bool) (s : Mem R) :
    TM2.stepAux (onSym f) (some sym) s = TM2.stepAux (f sym) (some sym) s := by
  cases sym <;> rfl

noncomputable def code {R PC : Type} [Fintype R] [DecidableEq R]
    (pg : PC → Ins R PC) (i : PC) : Code R PC :=
  match pg i with
  | .halt => .halt
  | .put r w k => pushWord r w (stopAt k)
  | .drop r k => .pop r (fun _ _ => none) (stopAt k)
  | .pop1 r f k =>
      .pop r (fun _ o => o) (.branch (fun v => v.isSome)
        (onSym (fun a => pushAll Finset.univ.toList (fun j => if j = r then [] else f j a)
          (stopAt k)))
        (stopAt k))
  | .drain r f k =>
      .pop r (fun _ o => o) (.branch (fun v => v.isSome)
        (onSym (fun a => pushAll Finset.univ.toList (fun j => if j = r then [] else f j a)
          (stopAt i)))
        (stopAt k))
  | .branch r f => .peek r (fun _ o => o)
      (.branch (fun v => v.isSome) (onSym fun a => stopAt (f (some a))) (stopAt (f none)))

abbrev Cfg (R PC : Type) := TM2.Cfg (fun _ : R => Bool) PC (Option Bool)

def cfg {R PC : Type} (i : PC) (s : Mem R) : Cfg R PC :=
  ⟨some i, none, s⟩

def Reach {α : Type} (f : α → Option α) (n : ℕ) (u v : α) :=
  ∃ k ≤ n, (flip Option.bind f)^[k] (some u) = some v

namespace Reach
variable {α : Type} {f : α → Option α} {a b c : α} {h k : ℕ}
theorem refl : Reach f 0 a a := ⟨0, le_rfl, rfl⟩
theorem one (he : f a = some b) : Reach f 1 a b := ⟨1, le_rfl, he⟩
theorem trans (x : Reach f h a b) (y : Reach f k b c) : Reach f (h + k) a c := by
  obtain ⟨h', hl, he⟩ := x; obtain ⟨k', kl, ke⟩ := y
  exact ⟨k' + h', by omega, by rw [Function.iterate_add_apply, he, ke]⟩
theorem mono (x : Reach f h a b) (hl : h ≤ k) : Reach f k a b := by
  obtain ⟨t, ht, he⟩ := x; exact ⟨t, ht.trans hl, he⟩
end Reach

abbrev step {R PC : Type} [Fintype R] [DecidableEq R] (pg : PC → Ins R PC) :=
  TM2.step (code pg)

private lemma br {R PC : Type} [Fintype R] [DecidableEq R] {pg : PC → Ins R PC} {i r f}
    (he : pg i = .branch r f) (s : Mem R) :
    Reach (step pg) 1 (cfg i s) (cfg (f (s r).head?) s) := by
  apply Reach.one
  cases h : (s r).head? with
  | none => simp [cfg, step, code, he, TM2.step, TM2.stepAux, h, stopAt]
  | some a => simp [cfg, step, code, he, TM2.step, TM2.stepAux, h, onSym_aux, stopAt]

private lemma step_pop1 {R PC : Type} [Fintype R] [DecidableEq R] {pg : PC → Ins R PC} {i r f k}
    (he : pg i = .pop1 r f k) (s : Mem R) :
    Reach (step pg) 1 (cfg i s) (cfg k (popped s r f)) := by
  apply Reach.one
  cases hx : s r with
  | nil =>
      have eq : update s r [] = popped s r f := by
        funext j; by_cases hj : j = r <;> simp [popped, hx, hj]
      simp [cfg, step, code, he, TM2.step, TM2.stepAux, hx, stopAt, eq]
  | cons a tl =>
      simp only [cfg, step, TM2.step, code, he, TM2.stepAux, hx, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, onSym_aux,
        pushAll_aux _ _ _ _ _ Finset.univ.nodup_toList, Finset.mem_toList, Finset.mem_univ,
        if_true, stopAt, popped]
      congr 3; funext j; by_cases h : j = r <;> simp_all [update]

private lemma bulk {R PC : Type} [Fintype R] [DecidableEq R] {pg : PC → Ins R PC} {i r f k}
    (he : pg i = .drain r f k) (s : Mem R) :
    Reach (step pg) ((s r).length + 1) (cfg i s) (cfg k (drained s r f)) := by
  generalize hx : s r = xs
  induction xs generalizing s with
  | nil =>
      apply Reach.one
      have eq : update s r [] = drained s r f := by
        funext j; simp [drained, hx, update_apply]
      simp [cfg, code, step, he, TM2.step, TM2.stepAux, hx, stopAt, eq]
  | cons a xs ih =>
      let t : Mem R := fun j => if j = r then xs else f j a ++ s j
      have h1 : step pg (cfg i s) = some (cfg i t) := by
        simp only [cfg, step, TM2.step, code, he, TM2.stepAux, hx, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true, onSym_aux,
          pushAll_aux _ _ _ _ _ Finset.univ.nodup_toList, Finset.mem_toList, Finset.mem_univ,
          if_true, stopAt]
        congr 3; funext j; by_cases h : j = r <;> simp_all [t, update]
      have h2 := ih t (by simp [t])
      have eq : drained t r f = drained s r f := by
        funext j; by_cases h : j = r <;>
          simp [drained, t, h, hx, List.flatMap_append, List.append_assoc]
      rw [eq] at h2
      exact ((Reach.one h1).trans h2).mono (by simp; omega)

theorem sound {R PC : Type} [Fintype R] [DecidableEq R] {c : Cmd R} {s t n} (h : Eval c s t n)
    (pg : PC → Ins R PC) (g : Pos c → PC) (k : PC) (sub : ∀ j, pg (g j) = asm c g k j) :
    Reach (step pg) n (cfg (g (entry c)) s) (cfg k t) := by
  induction h generalizing k with
  | put s r w =>
      apply Reach.one
      change some (TM2.stepAux (code pg (g ())) _ _) = _
      have h : pg (g ()) = .put r w k := sub ()
      simp [code, h, pushWord_aux, stopAt, TM2.stepAux, cfg]
  | drop s r =>
      apply Reach.one
      change some (TM2.stepAux (code pg (g ())) _ _) = _
      have h : pg (g ()) = .drop r k := sub ()
      simp [code, h, stopAt, TM2.stepAux, cfg]
  | pop1 _ _ _ => exact step_pop1 (sub ()) _
  | drain _ _ _ => exact bulk (sub ()) _
  | seq _ _ ih jh =>
      exact (ih (g ∘ Sum.inl) _ (fun j => sub (.inl j))).trans
        (jh (g ∘ Sum.inr) k (fun j => sub (.inr j)))
  | @yes r p a b s t n hp _ ih =>
      have branch := br (pg := pg) (i := g none) (r := r)
        (f := fun o => if p o then g (some (.inl (entry a))) else g (some (.inr (entry b))))
        (sub none) s
      simp only [hp, if_true] at branch
      exact branch.trans (ih (fun j => g (some (.inl j))) k (fun j => sub (some (.inl j))))
  | @no r p a b s t n hp _ ih =>
      have branch := br (pg := pg) (i := g none) (r := r)
        (f := fun o => if p o then g (some (.inl (entry a))) else g (some (.inr (entry b))))
        (sub none) s
      simp only [hp, Bool.false_eq_true, if_false] at branch
      exact branch.trans (ih (fun j => g (some (.inr j))) k (fun j => sub (some (.inr j))))
  | @stop r p a s hn =>
      have branch := br (pg := pg) (i := g none) (r := r)
        (f := fun o => if p o then g (some (entry a)) else k) (sub none) s
      simp only [hn, Bool.false_eq_true, if_false] at branch; exact branch
  | @more r p a s t u h j hp _ _ ih jh =>
      have branch := br (pg := pg) (i := g none) (r := r)
        (f := fun o => if p o then g (some (entry a)) else k) (sub none) s
      simp only [hp, if_true] at branch
      exact (branch.trans (ih (g ∘ some) (g none) (fun j => sub (some j)))).trans (jh g k sub)
  | mono _ hl ih => exact (ih g k sub).mono hl

def pgm {R : Type} (c : Cmd R) : Option (Pos c) → Ins R (Option (Pos c))
  | none => .halt
  | some j => asm c some none j

noncomputable abbrev compiled {R : Type} [Fintype R] [DecidableEq R]
    (io : R) (c : Cmd R) : TM2ComputableAux Bool Bool where
  tm :=
    { K := R, k₀ := io, k₁ := io, Γ := fun _ => Bool,
      Λ := Option (Pos c), main := some (entry c), σ := Option Bool,
      initialState := none, m := code (pgm c) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

def singleWord {R : Type} [DecidableEq R] (i : R) (x : Word) : Mem R := update (fun _ => []) i x

theorem compile_run {R : Type} [Fintype R] [DecidableEq R] {io : R} {c : Cmd R} {x y n}
    (h : Eval c (singleWord io x) (singleWord io y) n) :
    OutputsWithin (compiled io c) x y (n+1) := by
  let W := compiled io c
  have hinit : initList W.tm (x.map W.inputAlphabet.invFun) =
      cfg (PC := Option (Pos c)) (some (entry c)) (singleWord io x) := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl, rfl, funext fun j => ?_⟩
    by_cases he : j = io
    · subst j; simp [initList, W, compiled, singleWord, Equiv.refl]
    · simp [initList, W, compiled, singleWord, update, he]
  have hstop : W.tm.step (cfg (PC := Option (Pos c)) none (singleWord io y)) =
      some (haltList W.tm (y.map W.outputAlphabet.invFun)) := by
    change some (TM2.stepAux (code (pgm c) none) _ _) = _
    apply congrArg some; apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl, rfl, funext fun j => ?_⟩
    by_cases he : j = io
    · subst j; simp [haltList, W, compiled, code, pgm, TM2.stepAux, singleWord, Equiv.refl]
    · simp [haltList, W, compiled, code, pgm, TM2.stepAux, singleWord, update, he]
  have hrun := sound h (pgm c) some none (fun _ => rfl)
  obtain ⟨k, hk, hr⟩ := hrun.trans (Reach.one hstop)
  exact ⟨⟨⟨k, hinit ▸ hr⟩, hk⟩⟩

-- Convenience `Eval` frame lemmas
lemma eval_drain1 {R : Type} [DecidableEq R] (src dst : R) (hne : src ≠ dst)
    (f : Bool → Word) (s : Mem R) :
    Eval (.drain src (fun j a => if j = dst then f a else []))
      s (update (update s src []) dst ((s src).reverse.flatMap f ++ s dst)) ((s src).length + 1) := by
  have heq : drained s src (fun j a => if j = dst then f a else []) =
      update (update s src []) dst ((s src).reverse.flatMap f ++ s dst) := by
    funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [drained, hne.symm]
    · by_cases hj2 : j = src
      · subst hj2; simp [drained, hj1]
      · simp [drained, hj1, hj2]
  rw [← heq]
  exact Eval.drain s src _

lemma eval_drain2 {R : Type} [DecidableEq R] (src d1 d2 : R)
    (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2) (f1 f2 : Bool → Word) (s : Mem R) :
    Eval (.drain src (fun j a => if j = d1 then f1 a else if j = d2 then f2 a else []))
      s (update (update (update s src []) d1 ((s src).reverse.flatMap f1 ++ s d1))
          d2 ((s src).reverse.flatMap f2 ++ s d2))
      ((s src).length + 1) := by
  have heq : drained s src (fun j a => if j = d1 then f1 a else if j = d2 then f2 a else []) =
      update (update (update s src []) d1 ((s src).reverse.flatMap f1 ++ s d1))
        d2 ((s src).reverse.flatMap f2 ++ s d2) := by
    funext j
    by_cases hj2 : j = d2
    · subst hj2; simp [drained, h2.symm, h12.symm]
    · by_cases hj1 : j = d1
      · subst hj1; simp [drained, h1.symm, hj2]
      · by_cases hjs : j = src
        · subst hjs; simp [drained, hj1, hj2]
        · simp [drained, hj1, hj2, hjs]
  rw [← heq]
  exact Eval.drain s src _

lemma eval_drain3 {R : Type} [DecidableEq R] (src d1 d2 d3 : R)
    (hs1 : src ≠ d1) (hs2 : src ≠ d2) (hs3 : src ≠ d3)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (f1 f2 f3 : Bool → Word) (s : Mem R) :
    Eval (.drain src (fun j a =>
        if j = d1 then f1 a else if j = d2 then f2 a else if j = d3 then f3 a else []))
      s (update (update (update (update s src []) d1 ((s src).reverse.flatMap f1 ++ s d1))
          d2 ((s src).reverse.flatMap f2 ++ s d2))
          d3 ((s src).reverse.flatMap f3 ++ s d3))
      ((s src).length + 1) := by
  have heq : drained s src (fun j a =>
        if j = d1 then f1 a else if j = d2 then f2 a else if j = d3 then f3 a else []) =
      update (update (update (update s src []) d1 ((s src).reverse.flatMap f1 ++ s d1))
          d2 ((s src).reverse.flatMap f2 ++ s d2))
          d3 ((s src).reverse.flatMap f3 ++ s d3) := by
    funext j
    by_cases hj3 : j = d3
    · subst hj3; simp [drained, hs3.symm, h13.symm, h23.symm]
    · by_cases hj2 : j = d2
      · subst hj2; simp [drained, hs2.symm, h12.symm, hj3]
      · by_cases hj1 : j = d1
        · subst hj1; simp [drained, hs1.symm, hj2, hj3]
        · by_cases hjs : j = src
          · subst hjs; simp [drained, hj1, hj2, hj3]
          · simp [drained, hj1, hj2, hj3, hjs]
  rw [← heq]
  exact Eval.drain s src _

lemma eval_pop1_1 {R : Type} [DecidableEq R] (src dst : R) (hne : src ≠ dst)
    (f : Bool → Word) (s : Mem R) (a : Bool) (tl : Word) (hs : s src = a :: tl) :
    Eval (.pop1 src (fun j x => if j = dst then f x else []))
      s (update (update s src tl) dst (f a ++ s dst)) 1 := by
  have heq : popped s src (fun j x => if j = dst then f x else []) =
      update (update s src tl) dst (f a ++ s dst) := by
    funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [popped, hs, hne.symm]
    · by_cases hj2 : j = src
      · subst hj2; simp [popped, hs, hj1]
      · simp [popped, hs, hj1, hj2]
  rw [← heq]
  exact Eval.pop1 s src _

lemma eval_pop1_2 {R : Type} [DecidableEq R] (src d1 d2 : R)
    (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2) (f1 f2 : Bool → Word)
    (s : Mem R) (a : Bool) (tl : Word) (hs : s src = a :: tl) :
    Eval (.pop1 src (fun j x => if j = d1 then f1 x else if j = d2 then f2 x else []))
      s (update (update (update s src tl) d1 (f1 a ++ s d1)) d2 (f2 a ++ s d2)) 1 := by
  have heq : popped s src (fun j x => if j = d1 then f1 x else if j = d2 then f2 x else []) =
      update (update (update s src tl) d1 (f1 a ++ s d1)) d2 (f2 a ++ s d2) := by
    funext j
    by_cases hj2 : j = d2
    · subst hj2; simp [popped, hs, h2.symm, h12.symm]
    · by_cases hj1 : j = d1
      · subst hj1; simp [popped, hs, h1.symm, hj2]
      · by_cases hjs : j = src
        · subst hjs; simp [popped, hs, hj1, hj2]
        · simp [popped, hs, hj1, hj2, hjs]
  rw [← heq]
  exact Eval.pop1 s src _

end
end StackVM

namespace BinaryClockPadding

open StackVM

private inductive R | io | count | width | scratch deriving DecidableEq
private instance : Fintype R := Fintype.ofList [.io,.count,.width,.scratch] (by intro j; cases j <;> simp)
open R

private abbrev ones (n : ℕ) := List.replicate n true
private def word (p : ℕ) (x : List Bool) := ones p ++ false::x
private def cells (i c n v : List Bool) : Mem R
  | .io => i | .count => c | .width => n | .scratch => v
private theorem ui (i c n v w : List Bool) : update (cells i c n v) io w = cells w c n v := by
  funext j; cases j <;> rfl
private theorem uc (i c n v w : List Bool) : update (cells i c n v) count w = cells i w n v := by
  funext j; cases j <;> rfl
private theorem un (i c n v w : List Bool) : update (cells i c n v) width w = cells i c w v := by
  funext j; cases j <;> rfl
private theorem uv (i c n v w : List Bool) : update (cells i c n v) scratch w = cells i c n w := by
  funext j; cases j <;> rfl
private theorem flatUnary (x : List Bool) : x.flatMap (fun _ => [true]) = ones x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih, List.replicate_succ]

private theorem flatId (x : List Bool) : x.flatMap (fun b => [b]) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih]

private def testOne (v : Option Bool) := v.getD false
private def readPrefix : Cmd R := .loop io testOne (.pop1 io (fun j _ => if j=count then [true] else []))
private def measure : Cmd R := .drain io (fun j b => if j=scratch then [b] else if j=width then [true] else [])
private def restoreWord : Cmd R := .drain scratch (fun j b => if j=io then [b] else [])
private def copyWidth : Cmd R := .drain width (fun j _ => if j=scratch then [true] else if j=io then [true] else [])
private def restoreWidth : Cmd R := .drain scratch (fun j _ => if j=width then [true] else [])
private def body : Cmd R := .seq (.drop count) (.seq copyWidth restoreWidth)
private def times : Cmd R := .loop count Option.isSome body
private def clear : Cmd R := .drain width (fun _ _ => [])
private def program : Cmd R :=
  .seq readPrefix (.seq (.drop io) (.seq measure (.seq restoreWord (.seq (.put io [false]) (.seq times clear)))))

private lemma readRun (p : ℕ) (x : List Bool) : ∀ a : ℕ,
    Eval readPrefix (cells (word p x) (ones a) [] []) (cells (false::x) (ones (p+a)) [] []) (2*p+1) := by
  induction p with
  | zero =>
    intro a
    simpa [word,readPrefix] using (Eval.stop (r := io) (p := testOne)
      (a := Cmd.pop1 io (fun j _ => if j=count then [true] else [])) (s := cells (false::x) (ones a) [] []) rfl)
  | succ p ih =>
    intro a
    have h := eval_pop1_1 io count (by decide) (fun _ => [true])
      (cells (word (p+1) x) (ones a) [] []) true (word p x) (by simp [cells,word,List.replicate_succ])
    simp only [ui,uc,cells,List.singleton_append] at h
    have h' := ih (a+1)
    rw [show p+(a+1)=p+1+a by omega] at h'
    rw [show 2*(p+1)+1 = 1+1+(2*p+1) by omega]
    exact Eval.more (by simp [cells,testOne,word,List.replicate_succ]) h h'

private lemma widthRun (x c : List Bool) :
    Eval measure (cells x c [] []) (cells [] c (ones x.length) x.reverse) (x.length+1) := by
  have h := eval_drain2 io scratch width (by decide) (by decide) (by decide)
    (fun b => [b]) (fun _ => [true]) (cells x c [] [])
  simpa only [measure,ui,uc,un,uv,cells,List.flatMap_singleton, List.map_id,flatId,flatUnary,
    List.append_nil,List.length_reverse,Function.id_def] using h

private lemma restoreRun (x c n : List Bool) :
    Eval restoreWord (cells [] c n x.reverse) (cells x c n []) (x.length+1) := by
  have h := eval_drain1 scratch io (by decide) (fun b => [b]) (cells [] c n x.reverse)
  simpa [restoreWord,ui,uc,un,uv,cells,List.flatMap_singleton] using h

private lemma iterRun (x : List Bool) (n : ℕ) : ∀ p : ℕ, ∀ a : ℕ,
    Eval times (cells (word a x) (ones p) (ones n) [])
      (cells (word (p*n+a) x) [] (ones n) []) (p*(2*n+4)+1) := by
  intro p
  induction p with
  | zero =>
    intro a
    simpa [times] using (Eval.stop (r := count) (p := Option.isSome) (a := body)
      (s := cells (word a x) [] (ones n) []) rfl)
  | succ p ih =>
    intro a
    have hd : Eval (.drop count) (cells (word a x) (ones (p+1)) (ones n) [])
        (cells (word a x) (ones p) (ones n) []) 1 := by
      simpa only [uc,cells,List.replicate_succ,List.tail_cons] using
        (Eval.drop (cells (word a x) (ones (p+1)) (ones n) []) count)
    have h₁ := eval_drain2 width scratch io (by decide) (by decide) (by decide)
      (fun _ => [true]) (fun _ => [true]) (cells (word a x) (ones p) (ones n) [])
    have hword : ones n ++ word a x = word (n+a) x := by
      unfold word ones
      rw [List.replicate_add,List.append_assoc]
    simp only [cells,un,uv,ui,flatUnary,List.length_reverse,List.append_nil,List.length_replicate,hword] at h₁
    have h₂ := eval_drain1 scratch width (by decide) (fun _ => [true])
      (cells (word (n+a) x) (ones p) [] (ones n))
    simp only [cells,un,uv,ui,flatUnary,List.length_reverse,List.append_nil,List.length_replicate] at h₂
    have hb : Eval body _ _ (1+((n+1)+(n+1))) := Eval.seq hd (Eval.seq h₁ h₂)
    have htail := ih (n+a)
    rw [show (p+1)*n+a=p*n+(n+a) by ring]
    rw [show (p+1)*(2*n+4)+1 = 1+(1+((n+1)+(n+1)))+(p*(2*n+4)+1) by ring]
    exact Eval.more (by simp [cells,List.replicate_succ]) hb htail

private theorem progRun (p : ℕ) (x : List Bool) :
    Eval program (singleWord io (word p x)) (singleWord io (word (p*x.length) x))
      ((2*p+1)+(1+((x.length+1)+((x.length+1)+(1+((p*(2*x.length+4)+1)+(x.length+1))))))) := by
  have hs (w : List Bool) : singleWord io w = cells w [] [] [] := by funext j; cases j <;> rfl
  rw [hs,hs]
  have r := readRun p x 0
  simp only [Nat.add_zero,List.replicate_zero] at r
  have d := Eval.drop (cells (false::x) (ones p) [] []) io
  simp only [ui,cells,List.tail_cons] at d
  have f := Eval.put (cells x (ones p) (ones x.length) []) io [false]
  simp only [ui,cells,List.singleton_append] at f
  have t := iterRun x x.length p 0
  simp only [Nat.add_zero] at t
  have c : Eval clear (cells (word (p*x.length) x) [] (ones x.length) [])
      (cells (word (p*x.length) x) [] [] []) (x.length+1) := by
    have hh := Eval.drain (cells (word (p*x.length) x) [] (ones x.length) []) width (fun _ _ => [])
    have e : drained (cells (word (p*x.length) x) [] (ones x.length) []) width (fun _ _ => []) =
        cells (word (p*x.length) x) [] [] [] := by funext j; cases j <;> simp [drained,cells]
    simpa only [clear,e,cells,List.length_replicate] using hh
  exact Eval.seq r (Eval.seq d (Eval.seq (widthRun x _) (Eval.seq (restoreRun x _ _) (Eval.seq f (Eval.seq t c)))))

private theorem stepMachine : ∃ M : TM2ComputableAux Bool Bool, ∀ (p : ℕ) (x : List Bool),
    OutputsWithin M (word p x) (word (p*x.length) x) (12*(p+1)*(x.length+1)) := by
  refine ⟨compiled io program,?_⟩
  intro p x
  obtain ⟨h⟩ := compile_run (progRun p x)
  exact ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans (by nlinarith [Nat.zero_le (p*x.length)])⟩⟩

private lemma timesPow : ∀ k : ℕ, ∃ (M : TM2ComputableAux Bool Bool) (a : ℕ), ∀ p : ℕ, ∀ x : List Bool,
    OutputsWithin M (word p x) (word (p*x.length^k) x) (a*(p+1)*(x.length+1)^(k+1)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨compiled io (.put io []),2,?_⟩
    intro p x
    let w := word p x
    have e : Eval (.put io []) (singleWord io w) (singleWord io w) 1 := by
      simpa [singleWord] using Eval.put (singleWord io w) io ([] : List Bool)
    obtain ⟨r⟩ := compile_run e
    simp only [pow_zero,Nat.mul_one,zero_add,pow_one]
    exact ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans (by nlinarith [Nat.zero_le (p*x.length)])⟩⟩
  | succ k ih =>
    obtain ⟨M,a,h⟩ := ih
    obtain ⟨P,g⟩ := stepMachine
    obtain ⟨W,hw⟩ := BinaryTM2.compose_outputs_within M P
    refine ⟨W,a+32,?_⟩
    intro p x
    let n := x.length
    let f := p*n^k
    let B := (p+1)*(n+1)^(k+1)
    have hB : 1 ≤ B := by change 0 < (p+1)*(n+1)^(k+1); positivity
    have h₀ : (n+1)^k ≤ (n+1)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hf : f ≤ B := Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega : n ≤ n+1) k).trans h₀)
    have hn : n+1 ≤ B := by
      have uu : (n+1)^1 ≤ (n+1)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa only [pow_one] using uu.trans (Nat.le_mul_of_pos_left _ (by omega : 0<p+1))
    have v := hw _ _ _ _ _ (h p x) (g f x)
    have lim : a*(p+1)*(n+1)^(k+1) + 12*(f+1)*(n+1) + 2*((word f x).length+1)
        ≤ (a+32)*(p+1)*(n+1)^(k+1+1) := by
      have hwlen : (word f x).length = f+1+n := by simp [word,n]; omega
      rw [hwlen,pow_succ (n+1) (k+1)]
      have hbf : f+1 ≤ 2*B := by omega
      have hbd : f+1+n+1 ≤ 3*B := by omega
      have hb₁ := Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 12 hbf)
      have hb₂ := Nat.mul_le_mul_left 2 hbd
      have hₐ : a*(p+1)*(n+1)^(k+1)=a*B := by simp [B,Nat.mul_assoc]
      have hT : (a+32)*(p+1)*((n+1)^(k+1)*(n+1))=(a+32)*B*(n+1) := by simp [B,Nat.mul_assoc]
      rw [hₐ,hT]
      nlinarith [Nat.zero_le (a*B*n),Nat.zero_le (B*n)]
    obtain ⟨v⟩ := v
    have fe : f*n=p*n^(k+1) := by dsimp only [f]; ring
    change OutputsWithin W (word p x) (word (p*n^(k+1)) x) _
    rw [← fe]
    exact ⟨⟨⟨v.steps,v.evals_in_steps⟩,v.steps_le_m.trans lim⟩⟩

end BinaryClockPadding

theorem solution (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ p : ℕ, ∀ x : List Bool,
      HMBinPacking.OutputsWithin M (List.replicate p true ++ false::x)
        (List.replicate (p*x.length^k) true ++ false::x) (a*(p+1)*(x.length+1)^(k+1)) := by
  exact BinaryClockPadding.timesPow k

