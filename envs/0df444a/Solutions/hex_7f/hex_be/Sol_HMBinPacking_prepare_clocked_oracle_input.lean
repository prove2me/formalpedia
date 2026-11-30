-- Prove2me | solution 1 for HMBinPacking.prepare_clocked_oracle_input
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:30:49.332255+00:00
-- url     : https://prove2.me/submissions/dbd21738-f284-4c49-ace3-f36c20797591

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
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

namespace BinPackingHeader

open StackVM Function
noncomputable section
variable {K : Type} [DecidableEq K]

private abbrev U (n : ℕ) := List.replicate n true
private lemma uAdd (a b : ℕ) : U a ++ U b = U (a+b) := (List.replicate_add ..).symm
private lemma flatId (w : List Bool) : w.flatMap (fun b => [b]) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]
private lemma singleFlat (w : List Bool) : w.flatMap (fun _ => [true]) = U w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih,List.replicate_succ]

private def addU (m : Mem K) (r : K) (n : ℕ) := update m r (U n ++ m r)
private lemma addZero (m : Mem K) (r : K) : addU m r 0 = m := by simp [addU]
private lemma addBoth (m : Mem K) (r : K) (a b : ℕ) :
    addU (addU m r a) r b = addU m r (b+a) := by
  simp only [addU,update_self,update_idem]
  rw [← List.append_assoc,uAdd]
private lemma addOther (m : Mem K) {r c : K} (h : c ≠ r) (n : ℕ) : addU m r n c = m c :=
  update_of_ne h _ _
private lemma commute (m : Mem K) (r c : K) (h : r≠c) (n : ℕ) (w : Word) :
    addU (update m c w) r n = update (addU m r n) c w := by
  simp only [addU,update_of_ne h]
  exact update_comm h.symm .. 

private def empty (r : K) : Cmd K := .drain r (fun _ _ => [])
private lemma emptyRun (m : Mem K) (r : K) :
    Eval (empty r) m (update m r []) ((m r).length+1) := by
  have eq : drained m r (fun _ _ => []) = update m r [] := by
    funext i; by_cases h : i=r
    · subst i; simp [drained]
    · simp [drained,h,update_of_ne h]
  simpa only [empty,eq] using (Eval.drain m r (fun _ _ => []))

private def move (r t : K) (f : Bool → Word) : Cmd K := .drain r (fun j b => if j=t then f b else [])
private def copy (r t tmp : K) : Cmd K :=
  .seq (move r tmp (fun b => [b]))
    (.drain tmp (fun j b => if j=r then [b] else if j=t then [b] else []))
private lemma copyRun (m : Mem K) {r t tmp : K} (hrt : r≠t) (hrw : r≠tmp) (htw : t≠tmp)
    (h0 : m tmp=[]) :
    Eval (copy r t tmp) m (update m t (m r++m t)) (2*(m r).length+2) := by
  let s := update (update m r []) tmp (m r).reverse
  have h := eval_drain1 r tmp hrw (fun b => [b]) m
  simp only [flatId,h0,List.append_nil] at h
  have j := eval_drain2 tmp r t hrw.symm htw.symm hrt (fun b => [b]) (fun b => [b]) s
  have me : update (update (update s tmp []) r (m r)) t (m r++m t) = update m t (m r++m t) := by
    funext i
    by_cases a : i=t
    · subst i; simp
    · by_cases b : i=r
      · subst i; simp [s,update_of_ne a]
      · by_cases c : i=tmp
        · subst i; simp [s,update_of_ne a,update_of_ne b,h0]
        · simp [s,update_of_ne a,update_of_ne b,update_of_ne c]
  have htm : s tmp = (m r).reverse := by simp [s]
  have hrm : s r=[] := by simp [s,hrw]
  have hto : s t=m t := by simp [s,htw,hrt.symm]
  simp only [flatId,htm,hrm,hto,List.reverse_reverse,List.append_nil,List.length_reverse,me] at j
  rw [show 2*(m r).length+2=((m r).length+1)+((m r).length+1) by omega]
  exact Eval.seq h j

private def runLoop (r : K) (body : Cmd K) : Cmd K := .loop r Option.isSome (.seq (.drop r) body)

private theorem loopRun {r : K} {body : Cmd K} {s : ℕ → Mem K} (n C : ℕ)
    (hzero : ∀ j, s j r=[])
    (hb : ∀ j<n, ∀ z : Word, Eval body (update (s j) r z) (update (s (j+1)) r z) C) :
    Eval (runLoop r body) (update (s 0) r (U n)) (s n) (n*(C+2)+1) := by
  have go (v : ℕ) : ∀ j, j+v≤n →
      Eval (runLoop r body) (update (s j) r (U v)) (s (j+v)) (v*(C+2)+1) := by
    induction v with
    | zero =>
      intro j _
      have he : update (s j) r (U 0) = s j := by rw [show U 0 = s j r from (hzero j).symm]; simp
      rw [he]; simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add]
      exact Eval.stop (by simp [hzero])
    | succ v ih =>
      intro j hj
      have hd : Eval (.drop r) (update (s j) r (U (v+1))) (update (s j) r (U v)) 1 := by
        simpa only [update_self,update_idem,List.replicate_succ,List.tail_cons] using
          Eval.drop (update (s j) r (U (v+1))) r
      have htail := ih (j+1) (by omega)
      rw [show j+1+v = j+(v+1) by omega] at htail
      rw [show (v+1)*(C+2)+1=1+(1+C)+(v*(C+2)+1) by ring]
      exact Eval.more (by simp [List.replicate_succ]) (Eval.seq hd (hb j (by omega) _)) htail
  simpa only [Nat.zero_add] using go n 0 (by omega)

private def timesAdd (a b dest counter tmp : K) : Cmd K :=
  .seq (copy a counter tmp) (runLoop counter (copy b dest tmp))

private theorem timesRun (m : Mem K) {a b dest counter tmp : K} (n v : ℕ)
    (ac : a≠counter) (aw : a≠tmp) (bd : b≠dest) (bc : b≠counter) (bw : b≠tmp)
    (dc : dest≠counter) (dw : dest≠tmp) (cw : counter≠tmp)
    (ha : m a=U n) (hb : m b=U v) (hc : m counter=[]) (hw : m tmp=[]) :
    Eval (timesAdd a b dest counter tmp) m (addU m dest (n*v))
      ((2*n+2)+(n*((2*v+2)+2)+1)) := by
  let s := fun j => addU m dest (j*v)
  have e0 : s 0=m := by simp [s,addZero]
  have h0 := copyRun m ac aw cw hw
  simp only [ha,hc,List.append_nil,List.length_replicate] at h0
  have hl := loopRun (r := counter) (body := copy b dest tmp) (s := s) n (2*v+2)
    (fun j => (addOther m dc.symm _).trans hc) (fun j _ z => by
      have hh := copyRun (update (s j) counter z) bd bw dw (by simp [s,update_of_ne cw.symm,addOther m dw.symm,hw])
      have eb : update (s j) counter z b = U v := by simp [s,update_of_ne bc,addOther m bd,hb]
      rw [eb,List.length_replicate] at hh
      change Eval _ _ (addU (update (s j) counter z) dest v) _ at hh
      rw [commute _ _ _ dc,show addU (s j) dest v = s (j+1) from
        (addBoth m dest (j*v) v).trans (by congr 1; ring)] at hh
      exact hh)
  rw [e0] at hl
  exact Eval.seq h0 hl

private inductive Work | outer | previous | inner | tmp deriving DecidableEq
private instance : Fintype Work := Fintype.ofList [.outer,.previous,.inner,.tmp] (by intro j; cases j <;> simp)
private abbrev AKey (D : Type) := D ⊕ Work
private abbrev reg {D : Type} (r : D) : AKey D := .inl r
private abbrev ws {D : Type} (r : Work) : AKey D := .inr r

private def mulCost (n v : ℕ) := (2*n+2)+(n*((2*v+2)+2)+1)
private def powerBody {D : Type} [DecidableEq D] (a dest : D) : Cmd (AKey D) :=
  .seq (move (reg dest) (ws .previous) (fun b => [b]))
    (.seq (timesAdd (ws .previous) (reg a) (reg dest) (ws .inner) (ws .tmp)) (empty (ws .previous)))
private def power {D : Type} [DecidableEq D] (a e dest : D) : Cmd (AKey D) :=
  .seq (.put (reg dest) [true])
    (.seq (copy (reg e) (ws .outer) (ws .tmp)) (runLoop (ws .outer) (powerBody a dest)))
private def powerInnerCost (len v : ℕ) := (len+1)+(mulCost len v+(len+1))
private def powerCost (e v : ℕ) := 1+((2*e+2)+(e*(powerInnerCost (v^e) v+2)+1))

private lemma powerRun {D : Type} [DecidableEq D] (m : Mem (AKey D)) {a e dest : D} (n v : ℕ)
    (hne : a≠dest) (hne' : e≠dest) (hv : 1≤v) (ha : m (reg a)=U v) (he : m (reg e)=U n)
    (hd : m (reg dest)=[]) (clean : ∀ t, m (ws t)=[]) :
    Eval (power a e dest) m (update m (reg dest) (U (v^n))) (powerCost n v) := by
  let s := fun j : ℕ => update m (reg dest) (U (v^j))
  have hstart : Eval (.put (reg dest) [true]) m (s 0) 1 := by
    simpa [s,hd] using Eval.put m (reg dest) [true]
  have cp := copyRun (s 0) (r := reg e) (t := ws .outer) (tmp := ws .tmp)
    (by simp [reg,ws]) (by simp [reg,ws]) (by simp [ws]) (by simp [s,reg,ws,clean])
  have e0 : s 0 (reg e) = U n := by simp [s,reg,hne',he]
  have w0 : s 0 (ws .outer)=[] := by simp [s,reg,ws,clean]
  simp only [e0,w0,List.append_nil,List.length_replicate] at cp
  have loop := loopRun (s := s) (r := ws .outer) (body := powerBody a dest) n (powerInnerCost (v^n) v)
    (fun j => by simp [s,reg,ws,clean]) (fun j hj z => by
      let l := v^j
      let u := update (s j) (ws .outer) z
      let m₁ := update (update u (reg dest) []) (ws .previous) (U l)
      have ud : u (reg dest)=U l := by simp [u,s,l,reg,ws]
      have up : u (ws .previous)=[] := by simp [u,s,reg,ws,clean]
      have um : u (reg a)=U v := by simp [u,s,reg,ws,hne,ha]
      have mv := eval_drain1 (reg dest) (ws .previous) (by simp [reg,ws]) (fun b => [b]) u
      simp only [ud,up,flatId,List.reverse_replicate,List.append_nil,List.length_replicate] at mv
      have pr : m₁ (ws .previous)=U l := by simp [m₁]
      have ma : m₁ (reg a)=U v := by simp [m₁,reg,ws,hne,um]
      have ci : m₁ (ws .inner)=[] := by simp [m₁,u,s,reg,ws,clean]
      have ct : m₁ (ws .tmp)=[] := by simp [m₁,u,s,reg,ws,clean]
      have mul := timesRun m₁ (a := ws .previous) (b := reg a) (dest := reg dest)
        (counter := ws .inner) (tmp := ws .tmp) l v (by simp [ws]) (by simp [ws]) (by simpa [reg] using hne)
        (by simp [reg,ws]) (by simp [reg,ws]) (by simp [reg,ws]) (by simp [reg,ws]) (by simp [ws]) pr ma ci ct
      let m₂ := addU m₁ (reg dest) (l*v)
      have hp : m₂ (ws .previous) = U l := by simp [m₂,addU,reg,ws,m₁]
      have cl := emptyRun m₂ (ws .previous)
      rw [hp,List.length_replicate] at cl
      have ef : update m₂ (ws .previous) [] = update (s (j+1)) (ws .outer) z := by
        funext i
        rcases i with i|b
        · by_cases hi : i=dest
          · subst i; simp [m₂,m₁,u,s,addU,l,pow_succ,reg,ws]
          · simp [m₂,m₁,u,s,addU,hi,reg,ws]
        · cases b <;> simp [m₂,m₁,u,s,addU,reg,ws,clean]
      rw [ef] at cl
      have len : l ≤ v^n := Nat.pow_le_pow_right hv (Nat.le_of_lt hj)
      have hm : mulCost l v ≤ mulCost (v^n) v := by
        dsimp only [mulCost]
        have h := Nat.mul_le_mul_right ((2*v+2)+2) len
        omega
      refine (Eval.seq mv (Eval.seq mul cl)).mono ?_
      change l+1+(mulCost l v+(l+1)) ≤ powerInnerCost (v^n) v
      dsimp only [powerInnerCost]; omega)
  exact Eval.seq hstart (Eval.seq cp loop)

private def scan (src acc : K) (b : Bool) : Cmd K :=
  .loop src (fun o => o.getD false) (.pop1 src (fun j _ => if j=acc then [b] else []))
private theorem scanRun (src acc : K) (ne : src≠acc) (sym : Bool) (p : ℕ) (r : Word)
    (stop : r.headD false = false) : ∀ m : Mem K, m src=U p++r →
    Eval (scan src acc sym) m
      (update (update m src r) acc (List.replicate p sym ++ m acc)) (2*p+1) := by
  induction p with
  | zero =>
    intro m hm
    simp only [List.replicate_zero,List.nil_append] at hm ⊢
    rw [← hm,update_eq_self,update_eq_self]
    exact Eval.stop (by rw [hm]; cases r <;> simpa using stop)
  | succ p ih =>
    intro m hm
    have hs : m src=true::(U p++r) := by simpa [List.replicate_succ] using hm
    let m' := update (update m src (U p++r)) acc (sym::m acc)
    have h₁ := eval_pop1_1 src acc ne (fun _ => [sym]) m true _ hs
    have h₂ := ih m' (by simp [m',ne])
    have eq : update (update m' src r) acc (List.replicate p sym ++ m' acc) =
        update (update m src r) acc (List.replicate (p+1) sym ++ m acc) := by
      funext j
      by_cases hj : j=acc
      · subst j; simp only [update_self,m',List.replicate_succ',List.append_assoc,List.singleton_append]
      · by_cases hk : j=src
        · subst j; simp [hj]
        · simp [m',hj,hk]
    rw [eq] at h₂
    rw [show 2*(p+1)+1=1+1+(2*p+1) by omega]
    exact Eval.more (by simp [hs]) h₁ h₂

private def increment : Word → Word
  | [] => [true]
  | false::b => true::b
  | true::b => false::increment b

private theorem incrementBits (n : ℕ) : increment n.bits = (n+1).bits := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    cases b with
    | false =>
      by_cases hn : n=0
      · subst n; rfl
      · change increment (2*n).bits = (2*n+1).bits
        rw [Nat.bit0_bits _ hn,Nat.bit1_bits]; rfl
    | true =>
      change increment (2*n+1).bits=(2*n+1+1).bits
      rw [Nat.bit1_bits,show 2*n+1+1=2*(n+1) by omega,Nat.bit0_bits _ (by omega : n+1≠0)]
      simp [increment,ih]

private theorem incData (w : Word) : ∃ p r, w=U p++r ∧ r.headD false=false ∧
    increment w=List.replicate p false ++ true::r.tail ∧ p≤w.length := by
  induction w with
  | nil => exact ⟨0,[],rfl,rfl,rfl,le_rfl⟩
  | cons b w ih =>
    cases b with
    | false => exact ⟨0,false::w,rfl,rfl,rfl,Nat.zero_le _⟩
    | true =>
      obtain ⟨p,r,hh,hs,hi,hl⟩ := ih
      exact ⟨p+1,r,by simp [List.replicate_succ,← hh],hs,
        by simp [increment,hi,List.replicate_succ],by simp; omega⟩

private def incProgram (bits carry : K) : Cmd K :=
  .seq (scan bits carry false) (.seq (.drop bits)
    (.seq (.put bits [true]) (move carry bits (fun b => [b]))))

private theorem incRun (m : Mem K) (bits carry : K) (hne : bits≠carry) (hc : m carry=[]) :
    Eval (incProgram bits carry) m (update m bits (increment (m bits))) (3*(m bits).length+4) := by
  obtain ⟨p,r,hp,hs,hi,hl⟩ := incData (m bits)
  let s := update (update m bits r) carry (List.replicate p false)
  have h0 := scanRun bits carry hne false p r hs m hp
  simp only [hc,List.append_nil] at h0
  have h1 := Eval.drop s bits
  have es : s bits=r := by simp [s,hne]
  rw [es] at h1
  let t := update s bits r.tail
  have h2 := Eval.put t bits [true]
  have et : t bits=r.tail := by simp [t]
  rw [et,List.singleton_append] at h2
  let z := update t bits (true::r.tail)
  have h3 := eval_drain1 carry bits hne.symm (fun b => [b]) z
  have ec : z carry=List.replicate p false := by simp [z,t,s,hne.symm]
  have ez : z bits=true::r.tail := by simp [z]
  simp only [ec,ez,List.length_replicate,List.reverse_replicate,flatId,← hi] at h3
  have ef : update (update z carry []) bits (increment (m bits))=update m bits (increment (m bits)) := by
    funext j
    by_cases a : j=bits
    · subst j; simp
    · by_cases b : j=carry
      · subst j; simp [a,hc]
      · simp [z,t,s,a,b]
  rw [ef] at h3
  exact (Eval.seq h0 (Eval.seq h1 (Eval.seq h2 h3))).mono (by omega)

private theorem lenBits (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem bitsFromUnary (m : Mem K) (src bits carry : K) (n : ℕ)
    (h1 : src≠bits) (h2 : src≠carry) (h3 : bits≠carry)
    (hh : m src=U n) (hb : m bits=[]) (hc : m carry=[]) :
    Eval (runLoop src (incProgram bits carry)) m (update (update m src []) bits n.bits)
        (n*((3*n+4)+2)+1) := by
  let s := fun j : ℕ => update (update m src []) bits j.bits
  have go := loopRun (r := src) (body := incProgram bits carry) (s := s) n (3*n+4)
    (fun j => by simp [s,h1]) (fun j hj z => by
      let u := update (s j) src z
      have hu : u bits=j.bits := by simp [u,s,h1.symm]
      have hr := incRun u bits carry h3 (by simp [u,s,h2.symm,h3.symm,hc])
      rw [hu,incrementBits] at hr
      have ef : update u bits (j+1).bits = update (s (j+1)) src z := by
        funext k
        by_cases a : k=bits
        · subst k; simp [u,s,h1.symm]
        · by_cases b : k=src
          · subst k; simp [u,s,a]
          · simp [u,s,a,b]
      rw [ef] at hr
      exact hr.mono (by have hl := lenBits j; omega))
  have ein : update (s 0) src (U n) = m := by
    funext j
    by_cases a : j=src
    · subst j; simp [hh]
    · by_cases b : j=bits
      · subst j; simp [a,s,hb]
      · simp [s,a,b]
  rw [ein] at go
  exact go

private def emitNat {D : Type} [DecidableEq D] (a dest : D) : Cmd (AKey D) :=
  .seq (runLoop (reg a) (incProgram (ws .inner) (ws .tmp)))
    (.seq (.drain (ws .inner) (fun j b => if j=ws .tmp then [b] else if j=ws .outer then [true] else []))
      (.seq (move (ws .tmp) (reg dest) (fun b => [b]))
        (.seq (.put (reg dest) [false]) (move (ws .outer) (reg dest) (fun _ => [true])))))

private def emitCost (n : ℕ) := n*((3*n+4)+2)+1+
  ((n.bits.length+1)+((n.bits.length+1)+(1+(n.bits.length+1))))

private theorem emitRun {D : Type} [DecidableEq D] (m : Mem (AKey D)) {a dest : D} (n : ℕ)
    (hne : a≠dest) (ha : m (reg a)=U n) (clean : ∀ t, m (ws t)=[]) :
    Eval (emitNat a dest) m (update (update m (reg a) []) (reg dest)
      (ExponomialAssortment.FPTAS.encodeNat n ++ m (reg dest))) (emitCost n) := by
  let b := n.bits
  let s := update (update m (reg a) []) (ws .inner) b
  have h0 := bitsFromUnary m (reg a) (ws .inner) (ws .tmp) n (by simp [reg,ws]) (by simp [reg,ws])
    (by simp [ws]) ha (clean _) (clean _)
  have h1 := eval_drain2 (ws (D := D) .inner) (ws .tmp) (ws .outer) (by simp [ws]) (by simp [ws]) (by simp [ws])
    (fun z => [z]) (fun _ => [true]) s
  have hi : s (ws .inner)=b := by simp [s]
  have ht : s (ws .tmp)=[] := by simp [s,reg,ws,clean]
  have ho : s (ws .outer)=[] := by simp [s,reg,ws,clean]
  simp only [hi,ht,ho,flatId,singleFlat,List.length_reverse,List.append_nil] at h1
  let u := update (update (update s (ws .inner) []) (ws .tmp) b.reverse) (ws .outer) (U b.length)
  have h2 := eval_drain1 (ws .tmp) (reg dest) (by simp [reg,ws]) (fun z => [z]) u
  have hut : u (ws .tmp)=b.reverse := by simp [u,ws]
  have hud : u (reg dest)=m (reg dest) := by simp [u,s,reg,ws,hne.symm]
  simp only [hut,hud,flatId,List.reverse_reverse,List.length_reverse] at h2
  let v := update (update u (ws .tmp) []) (reg dest) (b++m (reg dest))
  have h3 := Eval.put v (reg dest) [false]
  have hvd : v (reg dest)=b++m (reg dest) := by simp [v]
  simp only [hvd,List.singleton_append] at h3
  let z := update v (reg dest) (false::(b++m (reg dest)))
  have h4 := eval_drain1 (ws .outer) (reg dest) (by simp [reg,ws]) (fun _ => [true]) z
  have hzo : z (ws .outer)=U b.length := by simp [z,v,u,reg,ws]
  have hzd : z (reg dest)=false::(b++m (reg dest)) := by simp [z]
  simp only [hzo,hzd,singleFlat,List.length_reverse,List.length_replicate] at h4
  have ef : update (update z (ws .outer) []) (reg dest) (U b.length++false::(b++m (reg dest))) =
      update (update m (reg a) []) (reg dest) (ExponomialAssortment.FPTAS.encodeNat n++m (reg dest)) := by
    funext i
    rcases i with i|t
    · by_cases h : i=dest
      · subst i; simp [ExponomialAssortment.FPTAS.encodeNat,b,List.append_assoc]
      · simp [z,v,u,s,h,reg,ws]
    · cases t <;> simp [z,v,u,s,reg,ws,clean]
  rw [ef] at h4
  exact Eval.seq h0 (Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)))

private def skip (src width : K) : Cmd K :=
  .seq (scan src width true) (.seq (.drop src) (runLoop width (.drop src)))

private theorem skipPayload (src width : K) (ne : src ≠ width) (bits tail : Word) :
    ∀ m : Mem K, m src = bits++tail → m width=U bits.length →
      Eval (runLoop width (.drop src)) m (update (update m src tail) width []) (3*bits.length+1) := by
  induction bits with
  | nil =>
    intro m hm hw
    simp only [List.nil_append] at hm
    have e : update (update m src tail) width []=m := by
      rw [← hm,update_eq_self,show ([]:Word)=m width from hw.symm,update_eq_self]
    rw [e]
    exact Eval.stop (by simp [hw])
  | cons b bs ih =>
    intro m hm hw
    let u := update m width (U bs.length)
    let v := update u src (bs++tail)
    have hd := Eval.drop m width
    simp only [hw,List.length_cons,List.replicate_succ,List.tail_cons] at hd
    have h2 := Eval.drop u src
    have eu : u src=b::(bs++tail) := by simpa [u,ne] using hm
    simp only [eu,List.tail_cons] at h2
    have h3 := ih v (by simp [v]) (by simp [v,u,ne.symm])
    have ef : update (update v src tail) width []=update (update m src tail) width [] := by
      funext j
      by_cases a : j=width
      · subst j; simp
      · by_cases c : j=src
        · subst j; simp [a]
        · simp [a,c,v,u]
    rw [ef] at h3
    rw [show 3*(b::bs).length+1=1+(1+1)+(3*bs.length+1) by simp; omega]
    exact Eval.more (by simp [hw,List.replicate_succ]) (Eval.seq hd h2) h3

open ExponomialAssortment.FPTAS (encodeNat encodeRat encodeInt)

private def fieldCost (p : ℕ) := (2*p.bits.length+1)+(1+(3*p.bits.length+1))
private theorem skipRun (src width : K) (ne : src≠width) (p : ℕ) (tail : Word) (m : Mem K)
    (hm : m src=encodeNat p++tail) (hw : m width=[]) :
    Eval (skip src width) m (update m src tail) (fieldCost p) := by
  let n := p.bits.length
  let r := p.bits++tail
  have e : m src=U n++(false::r) := by simpa [encodeNat,n,r,List.append_assoc] using hm
  have h := scanRun src width ne true n (false::r) rfl m e
  simp only [hw,List.append_nil] at h
  let s := update (update m src (false::r)) width (U n)
  have hd := Eval.drop s src
  have er : s src=false::r := by simp [s,ne]
  simp only [er,List.tail_cons] at hd
  let u := update s src r
  have hp := skipPayload src width ne p.bits tail u (by simp [u,r]) (by simp [u,s,ne.symm,n])
  have ef : update (update u src tail) width []=update m src tail := by
    funext j
    by_cases a : j=width
    · subst j; simp [ne.symm,hw]
    · by_cases b : j=src
      · subst j; simp [a]
      · simp [a,b,s,u]
  rw [ef] at hp
  exact Eval.seq h (Eval.seq hd hp)

private abbrev fields (vs : List ℕ) := vs.flatMap encodeNat
private def countPairs (src width c : K) : Cmd K :=
  .loop src Option.isSome (.seq (skip src width) (.seq (skip src width) (.put c [true])))
private def pairsCost (vs : List ℕ) := 5*(fields vs).length+5*vs.length+1
private lemma natCodeNonempty (p : ℕ) (xs : Word) : (encodeNat p++xs).head?.isSome = true := by
  have hn : encodeNat p++xs ≠ [] := by simp [encodeNat]
  cases he : encodeNat p++xs <;> simp_all
private theorem pairsRun (src w c : K) (sw : src≠w) (sc : src≠c) (wc : w≠c) (n : ℕ) :
    ∀ (vs : List ℕ) (m : Mem K), vs.length=2*n → m src=fields vs → m w=[] →
      Eval (countPairs src w c) m (update (update m src []) c (U n++m c)) (pairsCost vs) := by
  induction n with
  | zero =>
    intro vs m hl hs hw
    have ev : vs=[] := by simpa using hl
    subst vs
    change m src=[] at hs
    have er : update (update m src []) c (U 0++m c)=m := by simp [← hs]
    rw [er]
    exact Eval.stop (by simp [hs])
  | succ n ih =>
    intro vs m hl hs hw
    rcases vs with _|⟨a,vs⟩
    · simp at hl
    rcases vs with _|⟨b,vs⟩
    · simp at hl; omega
    let t := fields vs
    have eq : m src = encodeNat a ++ (encodeNat b++t) := by simpa [fields,t] using hs
    have h₁ := skipRun src w sw a (encodeNat b++t) m eq hw
    let m₁ := update m src (encodeNat b++t)
    have h₂ := skipRun src w sw b t m₁ (by simp [m₁]) (by simp [m₁,sw.symm,hw])
    let m₂ := update m₁ src t
    have put := Eval.put m₂ c [true]
    have cv : m₂ c=m c := by simp [m₂,m₁,sc.symm]
    simp only [cv,List.singleton_append] at put
    let m₃ := update m₂ c (true::m c)
    have hr := ih vs m₃ (by simp at hl; omega) (by simp [m₃,m₂,t,sc]) (by simp [m₃,m₂,m₁,wc,sw.symm,hw])
    have ef : update (update m₃ src []) c (U n++m₃ c) =
        update (update m src []) c (U (n+1)++m c) := by
      funext j
      by_cases h : j=c
      · subst j; simp only [update_self,m₃,List.replicate_succ',List.append_assoc,List.singleton_append]
      · by_cases b : j=src
        · subst j; simp [h]
        · simp [m₃,m₂,m₁,h,b]
    rw [ef] at hr
    have step := Eval.more (r := src) (p := Option.isSome) (by rw [eq]; exact natCodeNonempty ..)
      (Eval.seq h₁ (Eval.seq h₂ put)) hr
    apply step.mono
    simp [fieldCost,pairsCost,fields,encodeNat,List.length_append] <;> omega

private def getDimension (src width d : K) : Cmd K :=
  .seq (skip src width) (.seq (skip src width) (.seq (skip src width) (countPairs src width d)))
private theorem dimensionRun (src w d : K) (sw : src≠w) (sd : src≠d) (wd : w≠d) (n : ℕ)
    (vs : List ℕ) (m : Mem K) (hl : vs.length=2*n+3) (hs : m src=fields vs) (hw : m w=[]) :
    Eval (getDimension src w d) m (update (update m src []) d (U n++m d))
      (5*(fields vs).length+5*vs.length+16) := by
  rcases vs with _|⟨a,vs⟩
  · simp at hl
  rcases vs with _|⟨b,vs⟩
  · simp at hl
  rcases vs with _|⟨c,vs⟩
  · simp at hl
  let s₁ := update m src (fields (b::c::vs))
  let s₂ := update s₁ src (fields (c::vs))
  let s₃ := update s₂ src (fields vs)
  have ha := skipRun src w sw a (fields (b::c::vs)) m (by simpa [fields] using hs) hw
  have hb := skipRun src w sw b (fields (c::vs)) s₁ (by simp [s₁,fields]) (by simp [s₁,sw.symm,hw])
  have hc := skipRun src w sw c (fields vs) s₂ (by simp [s₂,fields]) (by simp [s₂,s₁,sw.symm,hw])
  have hp := pairsRun src w d sw sd wd n vs s₃ (by simp at hl; omega)
    (by simp [s₃]) (by simp [s₃,s₂,s₁,sw.symm,hw])
  have ef : update (update s₃ src []) d (U n++s₃ d) = update (update m src []) d (U n++m d) := by
    simp [s₃,s₂,s₁,sd.symm]
  rw [ef] at hp
  apply (Eval.seq ha (Eval.seq hb (Eval.seq hc hp))).mono
  simp [pairsCost,fieldCost,fields,encodeNat,List.length_append] <;> omega

private inductive Raw | io | saved | rev | input deriving DecidableEq
private instance : Fintype Raw := Fintype.ofList [.io,.saved,.rev,.input] (by intro j; cases j <;> simp)
private inductive NumR | len | d | three | kval | two | cube | exp | fuel | pp | dim | sigma deriving DecidableEq
private instance : Fintype NumR := Fintype.ofList [.len,.d,.three,.kval,.two,.cube,.exp,.fuel,.pp,.dim,.sigma]
  (by intro j; cases j <;> simp)

private abbrev Addr := Raw ⊕ NumR
private abbrev Bank := AKey Addr
private abbrev raw (r : Raw) : Bank := reg (.inl r)
private abbrev num (r : NumR) : Bank := reg (.inr r)
private abbrev Words := Raw → Word
private abbrev Values := NumR → ℕ
private def bank (w : Words) (p : Values) : Mem Bank
  | .inl (.inl r) => w r
  | .inl (.inr r) => U (p r)
  | .inr _ => []
private theorem setRaw (w : Words) (p : Values) (r : Raw) (v : Word) :
    update (bank w p) (raw r) v = bank (update w r v) p := by
  funext j; rcases j with (j|j)|j
  · by_cases h : j=r
    · subst j; simp [bank]
    · simp [bank,raw,reg,h]
  · rfl
  · rfl
private theorem setNum (w : Words) (p : Values) (r : NumR) (n : ℕ) :
    update (bank w p) (num r) (U n) = bank w (update p r n) := by
  funext j; rcases j with (j|j)|j
  · rfl
  · by_cases h : j=r
    · subst j; simp [bank]
    · simp [bank,num,reg,h]
  · rfl

private inductive Op
  | const (dst : NumR) (v : ℕ)
  | plus (a dst : NumR) (h : a≠dst)
  | mul (a b dst : NumR) (h : b≠dst)
  | pow (a e dst : NumR) (ha : a≠dst) (he : e≠dst)

private def Op.code : Op → Cmd Bank
  | .const r v => .put (num r) (U v)
  | .plus a r _ => copy (num a) (num r) (ws .tmp)
  | .mul a b r _ => timesAdd (num a) (num b) (num r) (ws .inner) (ws .tmp)
  | .pow a e r _ _ => power (.inr a) (.inr e) (.inr r)

private def Op.dst : Op → NumR
  | .const r _ | .plus _ r _ | .mul _ _ r _ | .pow _ _ r _ _ => r
private def Op.value : Op → Values → ℕ
  | .const d n,p => n+p d
  | .plus a d _,p => p a+p d
  | .mul a b d _,p => (p a)*(p b)+p d
  | .pow a e _ _ _,p => p a ^ p e
private def Op.after (op : Op) (p : Values) : Values := update p op.dst (op.value p)
private def Op.cost : Op → Values → ℕ
  | .const ..,_ => 1
  | .plus a _ _,p => 2*p a+2
  | .mul a b _ _,p => mulCost (p a) (p b)
  | .pow a e _ _ _,p => powerCost (p e) (p a)
private def Op.valid : Op → Values → Prop
  | .pow a _ r _ _,p => 1≤p a ∧ p r=0
  | _,_ => True

private theorem Op.run (op : Op) (w : Words) (p : Values) (h : op.valid p) :
    Eval op.code (bank w p) (bank w (op.after p)) (op.cost p) := by
  cases op with
  | const d v =>
    have hh := Eval.put (bank w p) (num d) (U v)
    change Eval _ _ (update (bank w p) (num d) (U v++U (p d))) _ at hh
    rw [uAdd,setNum] at hh
    exact hh
  | plus a d ne =>
    have hh := copyRun (bank w p) (r := num a) (t := num d) (tmp := ws .tmp) (by simpa [num,reg] using ne)
      (by simp [num,reg,ws]) (by simp [num,reg,ws]) rfl
    change Eval _ _ (update (bank w p) (num d) (U (p a)++U (p d))) (2*(U (p a)).length+2) at hh
    rw [uAdd,setNum,List.length_replicate] at hh
    exact hh
  | mul a b d ne =>
    have hh := timesRun (bank w p) (a := num a) (b := num b) (dest := num d)
      (counter := ws .inner) (tmp := ws .tmp) (p a) (p b) (by simp [num,reg,ws]) (by simp [num,reg,ws])
      (by simpa [num,reg] using ne) (by simp [num,reg,ws]) (by simp [num,reg,ws]) (by simp [num,reg,ws])
      (by simp [num,reg,ws]) (by simp [ws]) rfl rfl rfl rfl
    change Eval _ _ (update (bank w p) (num d) (U (p a*p b)++U (p d))) _ at hh
    rw [uAdd,setNum] at hh
    exact hh
  | pow a e d na ne =>
    obtain ⟨ha,hd⟩ := h
    have hh := powerRun (bank w p) (a := (Sum.inr a : Addr)) (e := .inr e) (dest := .inr d)
      (p e) (p a) (by simpa using na) (by simpa using ne) ha rfl rfl (by simp [bank,reg,hd]) (fun _ => rfl)
    change Eval _ _ (update (bank w p) (num d) (U (p a^p e))) _ at hh
    rw [setNum] at hh
    exact hh

private def numeric : List Op → Cmd Bank
  | [] => .put (raw .io) []
  | x::xs => .seq x.code (numeric xs)
private def calcValues : List Op → Values → Values
  | [], p => p
  | x::xs,p => calcValues xs (x.after p)
private def calcCost : List Op → Values → ℕ
  | [],_ => 1
  | x::xs,p => x.cost p + calcCost xs (x.after p)
private def validProgram : List Op → Values → Prop
  | [],_ => True
  | x::xs,p => x.valid p ∧ validProgram xs (x.after p)
private theorem calcRun (xs : List Op) (w : Words) : ∀ p : Values, validProgram xs p →
    Eval (numeric xs) (bank w p) (bank w (calcValues xs p)) (calcCost xs p) := by
  induction xs with
  | nil =>
    intro p _
    simpa [numeric,calcValues,calcCost] using Eval.put (bank w p) (raw .io) ([] : Word)
  | cons x xs ih =>
    intro p h
    exact Eval.seq (x.run w p h.1) (ih _ h.2)

private def Op.small (op : Op) (p : Values) (B : ℕ) : Prop :=
  match op with
  | .const .. => True
  | .plus a _ _ => p a ≤ B
  | .mul a b _ _ => p a ≤ B ∧ p b ≤ B
  | .pow a e _ _ _ => p a ≤ B ∧ p e ≤ B ∧ p a ^ p e ≤ B
private theorem Op.clock (op : Op) (p : Values) (B : ℕ) (h : op.small p B) : op.cost p ≤ 100*(B+1)^5 := by
  cases op with
  | const => change 0 < 100*(B+1)^5; positivity
  | plus a r ne =>
    change p a ≤ B at h
    change 2*p a+2 ≤ _
    calc
      _ ≤ 2*B+2 := by omega
      _ ≤ _ := by ring_nf; omega
  | mul a b r ne =>
    obtain ⟨ha,hb⟩ := h
    change mulCost (p a) (p b) ≤ _
    calc
      _ ≤ mulCost B B := by unfold mulCost; gcongr
      _ ≤ _ := by unfold mulCost; ring_nf; omega
  | pow a e d ha he =>
    obtain ⟨ha,he,hp⟩ := h
    change powerCost (p e) (p a) ≤ _
    calc
      _ ≤ 1+((2*B+2)+(B*(powerInnerCost B B+2)+1)) := by
        unfold powerCost powerInnerCost mulCost; gcongr
      _ ≤ _ := by unfold powerInnerCost mulCost; ring_nf; omega

private def allSmall : List Op → Values → ℕ → Prop
  | [],_,_ => True
  | op::s,p,B => op.small p B ∧ allSmall s (op.after p) B
private theorem listClock (ops : List Op) (B : ℕ) : ∀ p, allSmall ops p B →
    calcCost ops p ≤ (ops.length+1)*(100*(B+1)^5+1) := by
  induction ops with
  | nil => intro p h; simp [calcCost]
  | cons op ops ih =>
    intro p h
    have h₁ := op.clock p B h.1
    have h₂ := ih _ h.2
    change op.cost p + calcCost ops (op.after p) ≤ _
    let G := 100*(B+1)^5+1
    change op.cost p + calcCost ops (op.after p) ≤ (ops.length+1+1)*G
    rw [Nat.succ_mul]
    change calcCost ops (op.after p) ≤ (ops.length+1)*G at h₂
    have ho : op.cost p ≤ G := by dsimp [G]; omega
    omega

private def ops (k : ℕ) : List Op := [
  .const .three 3, .const .kval k, .const .two 2,
  .pow .d .three .cube (by decide) (by decide), .mul .cube .kval .exp (by decide),
  .pow .two .exp .fuel (by decide) (by decide), .pow .d .d .pp (by decide) (by decide),
  .mul .d .pp .dim (by decide), .plus .pp .dim (by decide), .plus .dim .sigma (by decide),
  .plus .len .sigma (by decide), .plus .len .sigma (by decide), .const .sigma 7]

private def initialValues (I : Instance) : Values
  | .len => inputLength I | .d => I.d | _ => 0
private def fac (I : Instance) (k : ℕ) := 2^(k*I.d^3)
private def sigma (I : Instance) := D I+2*inputLength I+7
private def resultValues (I : Instance) (k : ℕ) : Values
  | .d => I.d | .len => inputLength I
  | .three => 3 | .kval => k | .two => 2 | .cube => I.d^3
  | .exp => k*I.d^3 | .fuel => fac I k | .pp => I.d^I.d
  | .dim => D I | .sigma => sigma I

private def instanceFields (I : Instance) := [I.B,I.d] ++
  List.ofFn I.s ++ List.ofFn I.a ++ [I.b]
private theorem encodedFields (I : Instance) : fields (instanceFields I) = encodeInstance I := by
  simp [instanceFields,fields,encodeInstance,encodeNatVec,List.append_assoc]
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
private theorem countFields (I : Instance) : (instanceFields I).length=2*I.d+3 := by
  simp [instanceFields]; omega
private lemma fieldCountBound (xs : List ℕ) : xs.length ≤ (fields xs).length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    change bs.length+1 ≤ (encodeNat b++fields bs).length
    simp [encodeNat] at *; omega
private lemma dimensionLength (I : Instance) : I.d ≤ inputLength I := by
  have hh := fieldCountBound (instanceFields I)
  rw [countFields,encodedFields] at hh
  change I.d ≤ (encodeInstance I).length
  omega

private theorem statesCorrect (I : Instance) (k : ℕ) :
    calcValues (ops k) (initialValues I) = resultValues I k := by
  funext r
  cases r <;> simp [calcValues,ops,Op.after,Op.dst,Op.value,initialValues,resultValues,D,sigma,fac,update,Nat.mul_comm (I.d^3) k] <;> ring
private theorem statesValid (I : Instance) (k : ℕ) : validProgram (ops k) (initialValues I) := by
  simp [validProgram,ops,Op.valid,Op.after,Op.dst,Op.value,initialValues,update,I.d_pos] <;> exact I.d_pos

private def mainSize (I : Instance) (k : ℕ) := fac I k + sigma I+inputLength I+1
private def workSize (I : Instance) (k : ℕ) := (k+8)*(mainSize I k+1)^3

private theorem parameterBounds (I : Instance) (k : ℕ) :
    let J := workSize I k
    I.d≤J ∧ inputLength I≤J ∧ 3≤J ∧ k≤J ∧ I.d^3≤J ∧ k*I.d^3≤J ∧
    fac I k≤J ∧ I.d^I.d≤J ∧ D I≤J ∧ sigma I≤J := by
  let B := mainSize I k
  have hl : inputLength I≤B := by dsimp [B,mainSize]; omega
  have hd := (dimensionLength I).trans hl
  have hb₁ : B+1≤(B+1)^3 := by calc
    _ = (B+1)^1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have one : 1≤(B+1)^3 := by omega
  have hJ : B≤workSize I k := by
    change B≤(k+8)*(B+1)^3
    exact (by omega : B≤(B+1)^3).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hcube : I.d^3 ≤ (B+1)^3 := Nat.pow_le_pow_left (by omega) _
  have he : k*I.d^3≤workSize I k := Nat.mul_le_mul (by omega) hcube
  have hk : k+8≤workSize I k := Nat.le_mul_of_pos_right _ one
  have hf : fac I k≤B := by dsimp [B,mainSize]; omega
  have hσ : sigma I≤B := by dsimp [B,mainSize]; omega
  have hdim : D I ≤ sigma I := by dsimp [sigma]; omega
  have hpp : I.d^I.d ≤ D I := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hd.trans hJ,hl.trans hJ,by omega,by omega,
    hcube.trans (Nat.le_mul_of_pos_left _ (by omega)),he,hf.trans hJ,hpp.trans (hdim.trans (hσ.trans hJ)),
    hdim.trans (hσ.trans hJ),hσ.trans hJ⟩

private theorem statesSmall (I : Instance) (k : ℕ) :
    allSmall (ops k) (initialValues I) (workSize I k) := by
  obtain ⟨hd,hl,h3,hk,hc,he,hf,hpp,hD,hσ⟩ := parameterBounds I k
  have hD' : I.d^I.d+I.d*I.d^I.d = D I := by simp [D,Nat.add_mul,Nat.add_comm]
  dsimp only [fac] at hf
  simp [allSmall,ops,Op.small,Op.after,Op.dst,Op.value,initialValues,update,Nat.mul_comm (I.d^3) k,
    hD',hd,hl,h3,hk,hc,he,hf,hpp,hD] <;> omega

private theorem numericRun (I : Instance) (k : ℕ) (w : Words) :
    Eval (numeric (ops k)) (bank w (initialValues I)) (bank w (resultValues I k))
      (14*(100*(workSize I k+1)^5+1)) := by
  have h := calcRun (ops k) w _ (statesValid I k)
  rw [statesCorrect] at h
  exact h.mono (listClock (ops k) _ _ (statesSmall I k))

private def splitWords (x : Word) : Words
  | .saved | .rev => x.reverse
  | _ => []
private def markedWords (x : Word) : Words
  | .saved => x.reverse
  | .input => x
  | _ => []
private def savedWords (x : Word) : Words
  | .saved => x.reverse
  | _ => []
private def measured (L : ℕ) : Values
  | .len => L
  | _ => 0
private def separate : Cmd Bank := .drain (raw .io) (fun j b =>
  if j=raw .saved then [b] else if j=raw .rev then [b] else if j=num .len then [true] else [])
private def readInput : Cmd Bank := .seq separate (.seq (move (raw .rev) (raw .input) (fun b => [b]))
    (getDimension (raw .input) (ws .tmp) (num .d)))
private def readCost (I : Instance) := (inputLength I+1)+
  ((inputLength I+1)+(5*inputLength I+5*(2*I.d+3)+16))
private theorem readRun (I : Instance) :
    Eval readInput (singleWord (raw .io) (encodeInstance I))
      (bank (savedWords (encodeInstance I)) (initialValues I)) (readCost I) := by
  let x := encodeInstance I
  let L := inputLength I
  let m := singleWord (raw .io) x
  have e0 : drained m (raw .io) (fun j b => if j=raw .saved then [b] else if j=raw .rev then [b]
      else if j=num .len then [true] else []) = bank (splitWords x) (measured L) := by
    funext j
    rcases j with (j|j)|j
    · cases j <;> simp [drained,m,singleWord,bank,splitWords,raw,num,reg,flatId]
    · cases j <;> simp [drained,m,singleWord,bank,measured,raw,num,reg,singleFlat,L,x,inputLength]
    · simp [drained,m,singleWord,bank,raw,num,reg]
  have h0 : Eval separate m (bank (splitWords x) (measured L)) (L+1) := by
    have hh := Eval.drain m (raw .io) (fun j b => if j=raw .saved then [b] else if j=raw .rev then [b]
      else if j=num .len then [true] else [])
    rw [e0] at hh
    simpa only [separate,m,singleWord,update_self,x,L,inputLength] using hh
  have h1 := eval_drain1 (raw .rev) (raw .input) (by decide) (fun b => [b]) (bank (splitWords x) (measured L))
  change Eval _ _ (update (update _ (raw .rev) []) (raw .input) (x.reverse.reverse.flatMap (fun b => [b])++[])) (x.reverse.length+1) at h1
  have er : update (update (splitWords x) Raw.rev []) Raw.input x=markedWords x := by funext r; cases r <;> rfl
  simp only [List.reverse_reverse,flatId,List.append_nil,setRaw,er,List.length_reverse] at h1
  let s := bank (markedWords x) (measured L)
  have h2 := dimensionRun (raw .input) (ws .tmp) (num .d) (by decide) (by decide) (by decide)
    I.d (instanceFields I) s (countFields I) (encodedFields I).symm rfl
  have ef : update (update s (raw .input) []) (num .d) (U I.d++s (num .d)) =
      bank (savedWords x) (initialValues I) := by
    funext j
    rcases j with (j|j)|j
    · cases j <;> rfl
    · cases j <;> simp [s,bank,raw,num,reg,measured,initialValues,L]
    · rfl
  rw [ef,encodedFields,countFields] at h2
  exact Eval.seq h0 (Eval.seq h1 h2)

private def writeNat (n : NumR) : Cmd Bank := emitNat (Sum.inr n : Addr) (.inl .io)
private theorem writeNatRun (n : NumR) (w : Words) (p : Values) :
    Eval (writeNat n) (bank w p)
      (bank (update w Raw.io (encodeNat (p n)++w .io)) (update p n 0)) (emitCost (p n)) := by
  have h := emitRun (bank w p) (a := Sum.inr n) (dest := Sum.inl Raw.io) (p n)
    (by simp) rfl (fun _ => rfl)
  change Eval _ _ (update (update (bank w p) (num n) (U 0)) (raw .io) (encodeNat (p n)++w .io)) _ at h
  rw [setNum,setRaw] at h
  exact h

private def powerTail : Word := [true,true,false,true]
private theorem powDigits (n : ℕ) : (2^n).bits= List.replicate n false++[true] := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]; rfl

private theorem radiusCode (n : ℕ) : encodeRat (2^n : ℚ) =
    false::(U n ++ true :: false :: (List.replicate n false ++ powerTail)) := by
  rw [show (2^n : ℚ)=((2^n : ℕ) : ℚ) by norm_cast]
  simp only [encodeRat,encodeInt,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,
    Int.natCast_nonneg,not_lt_of_ge,decide_false,encodeNat,powDigits,List.length_append,
    List.length_replicate,List.length_singleton,Nat.one_bits]
  rw [List.replicate_succ']
  simp [powerTail,List.append_assoc]
private theorem flatRep (b b' : Bool) (n : ℕ) :
    (List.replicate n b).flatMap (fun _ => [b']) = List.replicate n b' := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private def writeRadius : Cmd Bank :=
  .seq (.put (raw .io) powerTail) (.seq (.drain (num .len) (fun j _ =>
     if j=ws .tmp then [true] else if j=raw .io then [false] else []))
    (.seq (.put (raw .io) [true,false]) (.seq (move (ws .tmp) (raw .io) (fun _ => [true]))
      (.put (raw .io) [false]))))
private theorem writeRadiusRun (w : Words) (p : Values) :
    Eval writeRadius (bank w p)
      (bank (update w Raw.io (encodeRat (2^(p .len) : ℚ)++w .io)) (update p NumR.len 0)) (2*p .len+5) := by
  let n := p NumR.len
  let m := bank w p
  let t := powerTail++w .io
  let s := update m (raw .io) t
  have h₀ : Eval (.put (raw .io) powerTail) m s 1 := Eval.put ..
  have h₁ := eval_drain2 (num .len) (ws .tmp) (raw .io) (by decide) (by decide) (by decide)
    (fun _ => [true]) (fun _ => [false]) s
  have en : s (num .len)=U n := rfl
  have et : s (ws .tmp)=[] := rfl
  have eo : s (raw .io)=t := rfl
  simp only [en,et,eo,List.reverse_replicate,flatRep,List.append_nil,List.length_replicate] at h₁
  let b := List.replicate n false++t
  let u := update (update (update s (num .len) []) (ws .tmp) (U n)) (raw .io) b
  have h₂ : Eval (.put (raw .io) [true,false]) u (update u (raw .io) (true::false::b)) 1 := Eval.put ..
  let z := update u (raw .io) (true::false::b)
  have h₃ := eval_drain1 (ws .tmp) (raw .io) (by decide) (fun _ => [true]) z
  have ezt : z (ws .tmp)=U n := rfl
  have ezi : z (raw .io)=true::false::b := rfl
  simp only [ezt,ezi,List.reverse_replicate,flatRep,List.length_replicate] at h₃
  let v := update (update z (ws .tmp) []) (raw .io) (U n ++ true::false::b)
  have h₄ := Eval.put v (raw .io) [false]
  have ef : update v (raw .io) ([false]++v (raw .io)) =
      bank (update w Raw.io (encodeRat (2^(p .len) : ℚ)++w .io)) (update p NumR.len 0) := by
    funext j
    rcases j with (j|j)|j
    · cases j <;> simp [v,z,u,s,m,raw,num,ws,reg,bank,b,t,n,radiusCode,List.append_assoc]
    · cases j <;> rfl
    · cases j <;> rfl
  rw [ef] at h₄
  exact (Eval.seq h₀ (Eval.seq h₁ (Eval.seq h₂ (Eval.seq h₃ h₄)))).mono (by dsimp only [n]; omega)

private def addContext : Cmd Bank :=
  .seq (.put (raw .io) [false]) (.seq (move (raw .saved) (raw .io) (fun b => [true,b]))
    (.seq (.put (raw .io) [true,false]) (move (num .fuel) (raw .io) (fun _ => [true,true]))))
private def wrap (g : ℕ) (x h : Word) : Word := (U g++false::x).flatMap (fun b => [true,b])++false::h

private lemma samePairs (n : ℕ) :
    (U n).flatMap (fun _ => [true,true])=(U n).flatMap (fun b => [true,b]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]
private theorem addContextRun (w : Words) (p : Values) (x : Word) (hs : w .saved=x.reverse) :
    Eval addContext (bank w p) (bank (update (update w Raw.saved []) Raw.io (wrap (p .fuel) x (w .io)))
      (update p NumR.fuel 0)) (x.length+p .fuel+4) := by
  let m := bank w p
  let s := update m (raw .io) (false::w .io)
  have h₀ : Eval (.put (raw .io) [false]) m s 1 := Eval.put ..
  have h₁ := eval_drain1 (raw .saved) (raw .io) (by decide) (fun b => [true,b]) s
  have e₁ : s (raw .saved)=x.reverse := hs
  have e₂ : s (raw .io)=false::w .io := rfl
  simp only [e₁,e₂,List.reverse_reverse,List.length_reverse] at h₁
  let a := x.flatMap (fun b => [true,b])++false::w .io
  let u := update (update s (raw .saved) []) (raw .io) a
  have h₂ : Eval (.put (raw .io) [true,false]) u (update u (raw .io) (true::false::a)) 1 := Eval.put ..
  let z := update u (raw .io) (true::false::a)
  have h₃ := eval_drain1 (num .fuel) (raw .io) (by decide) (fun _ => [true,true]) z
  have e₃ : z (num .fuel)=U (p .fuel) := rfl
  have e₄ : z (raw .io)=true::false::a := rfl
  simp only [e₃,e₄,List.reverse_replicate,List.length_replicate,samePairs] at h₃
  have ef : update (update z (num .fuel) []) (raw .io)
      ((U (p .fuel)).flatMap (fun b => [true,b])++true::false::a) =
      bank (update (update w Raw.saved []) Raw.io (wrap (p .fuel) x (w .io))) (update p NumR.fuel 0) := by
    funext j
    rcases j with (j|j)|j
    · cases j <;> simp [m,s,u,z,a,wrap,bank,raw,num,reg,List.append_assoc]
    · cases j <;> rfl
    · cases j <;> rfl
  rw [ef] at h₃
  exact (Eval.seq h₀ (Eval.seq h₁ (Eval.seq h₂ h₃))).mono (by omega)

private def allNum : List NumR := [.len,.d,.three,.kval,.two,.cube,.exp,.fuel,.pp,.dim,.sigma]
private def wipe : List NumR → Cmd Bank
  | [] => .put (raw .io) []
  | r::rs => .seq (empty (num r)) (wipe rs)
private def wiped : List NumR → Values → Values
  | [],p => p
  | r::rs,p => wiped rs (update p r 0)

private theorem wipeRun (rs : List NumR) (B : ℕ) (w : Words) : ∀ p : Values, (∀ r,p r ≤ B) →
    Eval (wipe rs) (bank w p) (bank w (wiped rs p)) ((rs.length+1)*(B+2)) := by
  induction rs with
  | nil =>
    intro p hp
    have h : Eval (.put (raw .io) []) (bank w p) (bank w p) 1 := by simpa using Eval.put (bank w p) (raw .io) []
    exact h.mono (by simp)
  | cons r rs ih =>
    intro p hp
    have h := emptyRun (bank w p) (num r)
    change Eval _ _ (update (bank w p) (num r) (U 0)) ((U (p r)).length+1) at h
    rw [setNum,List.length_replicate] at h
    have h' := ih (update p r 0) (fun j => by by_cases hj : j=r <;> simp [hj,hp])
    apply (Eval.seq h h').mono
    have hh := hp r
    change p r+1+(rs.length+1)*(B+2) ≤ (rs.length+1+1)*(B+2)
    calc
      _ ≤ (B+2)+(rs.length+1)*(B+2) := Nat.add_le_add_right (by omega) _
      _ = _ := by ring

private def writeOutput : Cmd Bank := .seq (writeNat .sigma) (.seq writeRadius
  (.seq (writeNat .dim) (.seq addContext (wipe allNum))))
private def headWord (I : Instance) :=
  encodeNat (D I) ++ encodeRat (2^inputLength I : ℚ) ++ encodeNat (sigma I)
private def wrapped (I : Instance) (k : ℕ) := wrap (fac I k) (encodeInstance I) (headWord I)
private def writeCost (I : Instance) (k : ℕ) := emitCost (sigma I) + ((2*inputLength I+5)+
  (emitCost (D I)+((inputLength I+fac I k+4)+12*(workSize I k+2))))

private theorem writeRun (I : Instance) (k : ℕ) :
    Eval writeOutput (bank (savedWords (encodeInstance I)) (resultValues I k))
      (singleWord (raw .io) (wrapped I k)) (writeCost I k) := by
  let x := encodeInstance I
  let p := resultValues I k
  let w₀ := savedWords x
  let p₁ := update p NumR.sigma 0
  let w₁ := update w₀ Raw.io (encodeNat (p .sigma)++w₀ .io)
  have h₁ := writeNatRun .sigma w₀ p
  have h₂ := writeRadiusRun w₁ p₁
  let p₂ := update p₁ NumR.len 0
  let w₂ := update w₁ Raw.io (encodeRat (2^(p₁ .len) : ℚ) ++ w₁ .io)
  have h₃ := writeNatRun .dim w₂ p₂
  let p₃ := update p₂ NumR.dim 0
  let w₃ := update w₂ Raw.io (encodeNat (p₂ .dim)++w₂ .io)
  have h₄ := addContextRun w₃ p₃ x rfl
  let w₄ := update (update w₃ Raw.saved []) Raw.io (wrap (p₃ .fuel) x (w₃ .io))
  let p₄ := update p₃ NumR.fuel 0
  have pb : ∀ r, p₄ r ≤ workSize I k := by
    obtain ⟨hd,hl,h3,hk,hc,he,hf,hpp,hD,hσ⟩ := parameterBounds I k
    intro r; cases r <;> simp [p₄,p₃,p₂,p₁,p,resultValues] <;> omega
  have h₅ := wipeRun allNum (workSize I k) w₄ p₄ pb
  have ef : bank w₄ (wiped allNum p₄) = singleWord (raw .io) (wrapped I k) := by
    funext j
    rcases j with (j|j)|j
    · cases j <;> simp [bank,raw,reg,w₄,w₃,w₂,w₁,w₀,p₃,p₂,p₁,p,resultValues,x,
        singleWord,wrapped,headWord,savedWords,List.append_assoc]
    · cases j <;> rfl
    · rfl
  rw [ef] at h₅
  exact Eval.seq h₁ (Eval.seq h₂ (Eval.seq h₃ (Eval.seq h₄ h₅)))

private def program (k : ℕ) : Cmd Bank := .seq readInput (.seq (numeric (ops k)) writeOutput)

private lemma emitBound (n J : ℕ) (h : n≤J) : emitCost n ≤ 20*(J+1)^2 := by
  have hn := (lenBits n).trans h
  have he : n*((3*n+4)+2) ≤ J*((3*J+4)+2) := by gcongr
  unfold emitCost
  calc
    _ ≤ J*((3*J+4)+2)+1+((J+1)+((J+1)+(1+(J+1)))) := by omega
    _ ≤ _ := by ring_nf; omega

private theorem clockBudget (I : Instance) (k : ℕ) :
    readCost I+(14*(100*(workSize I k+1)^5+1)+writeCost I k)+1 ≤
      (5000*(8*(k+8)+1)^5)*(mainSize I k)^15 := by
  let J := workSize I k
  let B := mainSize I k
  obtain ⟨hd,hl,h3,hk,hc,he,hf,hpp,hD,hσ⟩ := parameterBounds I k
  change I.d ≤ J at hd; change inputLength I ≤ J at hl
  change fac I k ≤ J at hf
  have hs := emitBound (sigma I) J hσ
  have hm := emitBound (D I) J hD
  have hu : J+1 ≤ (J+1)^5 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (n := J+1) (by omega) (by decide : 1≤5))
  have hv : (J+1)^2 ≤ (J+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsum : readCost I+(14*(100*(J+1)^5+1)+writeCost I k)+1 ≤ 5000*(J+1)^5 := by
    unfold readCost writeCost
    change (inputLength I+1+((inputLength I+1)+(5*inputLength I+5*(2*I.d+3)+16)))+
      (14*(100*(J+1)^5+1)+(emitCost (sigma I)+((2*inputLength I+5)+
      (emitCost (D I)+(inputLength I+fac I k+4+12*(J+2))))))+1 ≤ 5000*(J+1)^5
    omega
  have hB : 1≤B := by dsimp [B,mainSize]; omega
  have hB₃ : 1≤B^3 := Nat.one_le_pow _ _ hB
  have hbase : (B+1)^3≤(2*B)^3 := Nat.pow_le_pow_left (by omega) 3
  have hj : J+1≤(8*(k+8)+1)*B^3 := by
    change (k+8)*(B+1)^3+1 ≤ _
    calc
      _ ≤ (k+8)*(2*B)^3+B^3 := Nat.add_le_add (Nat.mul_le_mul_left _ hbase) hB₃
      _ = _ := by ring
  calc
    _ ≤ 5000*(J+1)^5 := hsum
    _ ≤ 5000*((8*(k+8)+1)*B^3)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by ring

private theorem prepare (k : ℕ) (I : Instance) :
    OutputsWithin (compiled (raw .io) (program k)) (encodeInstance I) (wrapped I k)
      ((5000*(8*(k+8)+1)^5)*(mainSize I k)^15) := by
  have tr := Eval.seq (readRun I) (Eval.seq (numericRun I k _) (writeRun I k))
  obtain ⟨h⟩ := compile_run tr
  exact ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans (clockBudget I k)⟩⟩


end
end BinPackingHeader

open ExponomialAssortment.FPTAS (encodeNat encodeRat)

theorem solution (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a b : ℕ), ∀ I : Instance,
      let x := encodeInstance I
      let L := inputLength I
      let F := 2 ^ (k * I.d ^ 3)
      let s := List.replicate F true ++ false::x
      let σ := D I + 2*L + 7
      let h := encodeNat (D I) ++ encodeRat (2^L : ℚ) ++ encodeNat σ
      OutputsWithin M x (s.flatMap (fun z => [true,z]) ++ false::h) (a*(F+σ+L+1)^b) := by
  exact ⟨StackVM.compiled (BinPackingHeader.raw .io) (BinPackingHeader.program k),_,15,BinPackingHeader.prepare k⟩
