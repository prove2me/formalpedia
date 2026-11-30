-- Prove2me | solution 1 for IntConeFPT.lemma_6_round_writer
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-11-27T11:56:21.100712+00:00
-- url     : https://prove2.me/submissions/5f32b0c0-b83a-439b-aefa-2bfa5f1f405b

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation
import Definitions.hex_93.hex_bf.Def_IntConeFPT_fracMerge
import Definitions.hex_84.hex_3c.Def_IntConeFPT_Homogenized
import Definitions.hex_12.hex_ae.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimePrimitives
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.hex_c9.hex_15.Thm_IntConeFPT_machine_of_polyTime
import Theorems.hex_6f.hex_d3.Thm_IntConeFPT_runsWithin_chain

/-!
# Lemma 6: constructive congruence-preserving rounding and certificate deduplication

1. `Lemma6RoundProof.expand2dMachine`: a hand-built machine that prepends `2 ^ d` zeros and a `1`
   to its input within `(|ctx| + 2 ^ d + 2) ^ 5` steps, so that `2 ^ d` is available in unary.
2. `MergeW`, `PE`, `RW`: bit-level tokenizer, parsers and printers for the mission encodings, with
   polynomial-time certificates and round-trip lemmas.
3. `R6.roundF`: on the padded input, parse the context and the fractional representation, compute
   the rounding of Lemma 6 on lists of rationals (floors, the pool of fractional indices, the
   chunk averages, the final generator), merge equal generators and print the certificate;
   `roundF_pt` is its polynomial-time certificate.
4. `R6.core_eq`, `R6.foldr_stepS`: the list computation equals the definitions of the statement.
5. `R6.final`: `IntConeFPT.machine_of_polyTime` turns `roundF` into a machine, and
   `IntConeFPT.runsWithin_chain` composes it with the padding machine.
-/

section PadMachine


set_option autoImplicit false

open Turing OnlineCRS.Combine IntConeFPT Function

namespace IntConeFPT.Lemma6RoundProof

/-! ### 1. Self-contained 5-register `StackVM` and `expand2dMachine` -/

namespace StackVM
noncomputable section

abbrev Word := List OnlineCRS.Combine.Sym
abbrev Mem (R : Type) := R → Word

inductive Cmd (R : Type)
  | put (r : R) (w : Word)
  | drop (r : R)
  | pop1 (r : R) (f : R → Sym → Word)
  | drain (r : R) (f : R → Sym → Word)
  | seq (a b : Cmd R)
  | cond (r : R) (p : Option Sym → Bool) (a b : Cmd R)
  | loop (r : R) (p : Option Sym → Bool) (a : Cmd R)

def popped {R : Type} [DecidableEq R] (s : Mem R) (r : R) (f : R → Sym → Word) : Mem R :=
  match s r with
  | [] => s
  | a :: tl => fun j => if j = r then tl else f j a ++ s j

def drained {R : Type} [DecidableEq R] (s : Mem R) (r : R) (f : R → Sym → Word) : Mem R :=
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
  | pop1 (r : R) (f : R → Sym → Word) (k : Q)
  | drain (r : R) (f : R → Sym → Word) (k : Q)
  | branch (r : R) (f : Option Sym → Q)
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

abbrev Code (R PC : Type) := TM2.Stmt (fun _ : R => Sym) PC (Option Sym)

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

def onSym {R PC : Type} (f : Sym → Code R PC) : Code R PC :=
  .branch (fun v => decide (v = some 0)) (f 0)
    (.branch (fun v => decide (v = some 1)) (f 1)
      (.branch (fun v => decide (v = some 2)) (f 2) (f 3)))

lemma onSym_aux {R PC : Type} [DecidableEq R] (f : Sym → Code R PC) (sym : Sym) (s : Mem R) :
    TM2.stepAux (onSym f) (some sym) s = TM2.stepAux (f sym) (some sym) s := by
  fin_cases sym <;> rfl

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

abbrev Cfg (R PC : Type) := TM2.Cfg (fun _ : R => Sym) PC (Option Sym)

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
    (io : R) (c : Cmd R) : Machine where
  tm :=
    { K := R, k₀ := io, k₁ := io, Γ := fun _ => Sym,
      Λ := Option (Pos c), main := some (entry c), σ := Option Sym,
      initialState := none, m := code (pgm c) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

def singleWord {R : Type} [DecidableEq R] (i : R) (x : Word) : Mem R := update (fun _ => []) i x

theorem compile_run {R : Type} [Fintype R] [DecidableEq R] {io : R} {c : Cmd R} {x y n}
    (h : Eval c (singleWord io x) (singleWord io y) n) :
    RunsWithin (compiled io c) x y ((n + 1 : ℕ) : ℝ) := by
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
  exact ⟨n + 1, le_rfl, ⟨⟨⟨k, hinit ▸ hr⟩, hk⟩⟩⟩

theorem runsWithin_of_eval {R : Type} [Fintype R] [DecidableEq R] {io : R} {c : Cmd R} {x y : Word}
    {n : ℕ} {T : ℝ} (h : Eval c (singleWord io x) (singleWord io y) n) (hT : ((n + 1 : ℕ) : ℝ) ≤ T) :
    RunsWithin (compiled io c) x y T := by
  obtain ⟨m, hm, hr⟩ := compile_run h
  exact ⟨m, hm.trans hT, hr⟩

lemma eval_drain1 {R : Type} [DecidableEq R] (src dst : R) (hne : src ≠ dst)
    (f : Sym → Word) (s : Mem R) :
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

lemma eval_pop1_1 {R : Type} [DecidableEq R] (src dst : R) (hne : src ≠ dst)
    (f : Sym → Word) (s : Mem R) (a : Sym) (tl : Word) (hs : s src = a :: tl) :
    Eval (.pop1 src (fun j x => if j = dst then f x else []))
      s (update (update s src tl) dst (f a ++ s dst)) 1 := by
  have heq : popped s src (fun j x => if j = dst then f x else []) =
      update (update s src tl) dst (f a ++ s dst) := by
    simp only [popped, hs]
    funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [hne.symm]
    · by_cases hj2 : j = src
      · subst hj2; simp [hj1]
      · simp [hj1, hj2]
  rw [← heq]
  exact Eval.pop1 s src _

lemma eval_pop1_2 {R : Type} [DecidableEq R] (src d1 d2 : R)
    (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (f1 f2 : Sym → Word) (s : Mem R) (a : Sym) (tl : Word) (hs : s src = a :: tl) :
    Eval (.pop1 src (fun j x => if j = d1 then f1 x else if j = d2 then f2 x else []))
      s (update (update (update s src tl) d1 (f1 a ++ s d1)) d2 (f2 a ++ s d2)) 1 := by
  have heq : popped s src (fun j x => if j = d1 then f1 x else if j = d2 then f2 x else []) =
      update (update (update s src tl) d1 (f1 a ++ s d1)) d2 (f2 a ++ s d2) := by
    simp only [popped, hs]
    funext j
    by_cases hj2 : j = d2
    · subst hj2; simp [h2.symm, h12.symm]
    · by_cases hj1 : j = d1
      · subst hj1; simp [h1.symm, hj2]
      · by_cases hj0 : j = src
        · subst hj0; simp [hj1, hj2]
        · simp [hj0, hj1, hj2]
  rw [← heq]
  exact Eval.pop1 s src _

end
end StackVM

section Expand2dEncodings

private lemma encNat_zero : encNat 0 = [] := by rfl

private lemma encNat_bit1 (n : ℕ) : encNat (2 * n + 1) = 1 :: encNat n := by
  rw [show 2 * n + 1 = ((n : Num).bit1 : ℕ) by simp [Num.cast_bit1, add_comm]]
  simp only [encNat, Computability.encodeNat, Num.of_to_nat]
  cases hn : (n : Num) with
  | zero => simp [Num.bit1, Computability.encodeNum, Computability.encodePosNum, bit]
  | pos p => simp [Num.bit1, Computability.encodeNum, Computability.encodePosNum, bit]

private lemma encNat_bit0 (n : ℕ) (hn : n ≠ 0) : encNat (2 * n) = 0 :: encNat n := by
  obtain ⟨m, hm⟩ : ∃ m : Num, (m : ℕ) = n := ⟨n, Num.to_of_nat n⟩
  subst n
  rw [← Num.cast_bit0]
  simp only [encNat, Computability.encodeNat, Num.of_to_nat]
  cases m with
  | zero => exact (hn rfl).elim
  | pos _ => rfl

private lemma encNat_ne_nil (n : ℕ) (hn : n ≠ 0) : encNat n ≠ [] := by
  obtain ⟨m, hm⟩ : ∃ m : Num, (m : ℕ) = n := ⟨n, Num.to_of_nat n⟩
  subst n
  simp only [encNat, Computability.encodeNat, Num.of_to_nat, ne_eq, List.map_eq_nil_iff]
  cases m with
  | zero => exact (hn rfl).elim
  | pos p => cases p <;> simp [Computability.encodeNum, Computability.encodePosNum]

private lemma encNat_length_eq_size (n : ℕ) : (encNat n).length = n.size := by
  obtain ⟨m, rfl⟩ : ∃ m : Num, (m : ℕ) = n := ⟨n, Num.to_of_nat n⟩
  simp only [encNat, Computability.encodeNat, Num.of_to_nat, List.length_map]
  cases m with
  | zero => rfl
  | pos p =>
      change (Computability.encodePosNum p).length = Nat.size (p : ℕ)
      rw [← PosNum.natSize_to_nat]
      induction p <;> simp_all [Computability.encodePosNum, PosNum.natSize]

private lemma encNat_mem_zero_or_one {n : ℕ} {s : Sym} (hs : s ∈ encNat n) : s = 0 ∨ s = 1 := by
  simp only [encNat, List.mem_map] at hs
  rcases hs with ⟨b, _, rfl⟩
  cases b <;> decide

private lemma three_not_mem_encNat (k : ℕ) : (3 : Sym) ∉ encNat k := by
  intro hs
  rcases encNat_mem_zero_or_one hs with h | h <;> exact absurd h (by decide)

private lemma exists_odd_mul_two_pow : ∀ k : ℕ, 1 ≤ k → ∃ e q : ℕ, k = (2 * q + 1) * 2 ^ e
  | 0, hk => by omega
  | k + 1, _ => by
      by_cases hodd : (k + 1) % 2 = 1
      · refine ⟨0, (k + 1) / 2, ?_⟩
        omega
      · have hev : (k + 1) % 2 = 0 := by omega
        have hk2 : 1 ≤ (k + 1) / 2 := by omega
        obtain ⟨e, q, hq⟩ := exists_odd_mul_two_pow ((k + 1) / 2) hk2
        refine ⟨e + 1, q, ?_⟩
        calc k + 1 = 2 * ((k + 1) / 2) := by omega
          _ = 2 * ((2 * q + 1) * 2 ^ e) := by rw [hq]
          _ = (2 * q + 1) * 2 ^ (e + 1) := by rw [pow_succ]; ring
termination_by k => k

private lemma encNat_odd_mul_two_pow (q e : ℕ) :
    encNat ((2 * q + 1) * 2 ^ e) = List.replicate e 0 ++ 1 :: encNat q := by
  induction e with
  | zero => simp [encNat_bit1]
  | succ e ih =>
      rw [show (2 * q + 1) * 2 ^ (e + 1) = 2 * ((2 * q + 1) * 2 ^ e) by rw [pow_succ]; ring,
        encNat_bit0 _ (by positivity), ih, List.replicate_succ, List.cons_append]

private lemma encNat_pred_zero (e : ℕ) : encNat (2 ^ e - 1) = List.replicate e 1 := by
  induction e with
  | zero => simp [encNat_zero]
  | succ e ih =>
      have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [show 2 ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 by rw [pow_succ']; omega,
        encNat_bit1, ih, List.replicate_succ]

private lemma encNat_pred_pos (q e : ℕ) (hq : q ≠ 0) :
    encNat ((2 * q + 1) * 2 ^ e - 1) = List.replicate e 1 ++ 0 :: encNat q := by
  induction e with
  | zero =>
      simp only [pow_zero, mul_one, Nat.add_sub_cancel, List.replicate_zero, List.nil_append]
      exact encNat_bit0 q hq
  | succ e ih =>
      have hpow : 1 ≤ (2 * q + 1) * 2 ^ e := Nat.succ_le_of_lt (by positivity)
      have hmul2 : (2 * q + 1) * 2 ^ (e + 1) = 2 * ((2 * q + 1) * 2 ^ e) := by rw [pow_succ]; ring
      rw [show (2 * q + 1) * 2 ^ (e + 1) - 1 = 2 * ((2 * q + 1) * 2 ^ e - 1) + 1 by omega,
        encNat_bit1, ih, List.replicate_succ, List.cons_append]

end Expand2dEncodings

section Expand2dMachine

open StackVM

abbrev EReg := Fin 5
abbrev eIO  : EReg := 0
abbrev eCtr : EReg := 1
abbrev ePad : EReg := 2
abbrev eTmp : EReg := 3
abbrev eScr : EReg := 4

private def eIsZero (o : Option Sym) : Bool := o == some 0
private def eIsSome (o : Option Sym) : Bool := o.isSome
private def eIsThree (o : Option Sym) : Bool := o == some 3

private def eDecr (ctr tmp : EReg) : Cmd EReg :=
  .seq
    (.loop ctr eIsZero (.seq (.drop ctr) (.put tmp [1])))
    (.seq (.drop ctr)
      (.seq (.cond ctr eIsSome (.put ctr [0]) (.put ctr []))
        (.drain tmp (fun j a => if j = ctr then [a] else []))))

private lemma eval_eDecr (ctr tmp : EReg) (hne : ctr ≠ tmp) (m : ℕ) (s : Mem EReg)
    (hctr : s ctr = encNat (m + 1)) (htmp : s tmp = []) :
    Eval (eDecr ctr tmp) s (update s ctr (encNat m)) (4 * (encNat (m + 1)).length + 5) := by
  obtain ⟨e, q, hmq⟩ := exists_odd_mul_two_pow (m + 1) (by omega)
  have hbits : encNat (m + 1) = List.replicate e 0 ++ 1 :: encNat q := by
    rw [hmq, encNat_odd_mul_two_pow]
  have hlen_e : e ≤ (encNat (m + 1)).length := by
    rw [hbits, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hloop : ∀ (k acc : ℕ) (s0 : Mem EReg)
      (_ : s0 ctr = List.replicate k 0 ++ 1 :: encNat q) (_ : s0 tmp = List.replicate acc 1),
      Eval (.loop ctr eIsZero (.seq (.drop ctr) (.put tmp [1])))
        s0 (update (update s0 ctr (1 :: encNat q)) tmp (List.replicate (k + acc) 1))
        (3 * k + 1) := by
    intro k
    induction k with
    | zero =>
        intro acc s0 h0 ht0
        simp only [List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero] at h0 ⊢
        have hmem : update (update s0 ctr (1 :: encNat q)) tmp (List.replicate acc 1) = s0 := by
          funext j
          by_cases hj2 : j = tmp
          · subst hj2; simp [ht0]
          · by_cases hj1 : j = ctr
            · subst hj1; simp [h0, hj2]
            · simp [hj1, hj2]
        rw [hmem]
        exact Eval.stop (by rw [h0]; rfl)
    | succ k ih =>
        intro acc s0 h0 ht0
        rw [List.replicate_succ, List.cons_append] at h0
        have e_drop : Eval (.drop ctr) s0 (update s0 ctr (List.replicate k 0 ++ 1 :: encNat q)) 1 := by
          simpa [h0] using Eval.drop s0 ctr
        have e_put : Eval (.put tmp [1]) (update s0 ctr (List.replicate k 0 ++ 1 :: encNat q))
            (update (update s0 ctr (List.replicate k 0 ++ 1 :: encNat q)) tmp (List.replicate (acc + 1) 1)) 1 := by
          have hs1 : update s0 ctr (List.replicate k 0 ++ 1 :: encNat q) tmp = List.replicate acc 1 := by
            simp [Function.update_apply, hne.symm, ht0]
          have hrep : ([1] ++ update s0 ctr (List.replicate k 0 ++ 1 :: encNat q) tmp) =
              List.replicate (acc + 1) 1 := by
            rw [hs1, List.replicate_succ]; rfl
          rw [← hrep]
          exact Eval.put _ tmp [1]
        let s1 := update (update s0 ctr (List.replicate k 0 ++ 1 :: encNat q)) tmp (List.replicate (acc + 1) 1)
        have hih := ih (acc + 1) s1 (by simp [s1, Function.update_apply, hne, hne.symm])
          (by simp [s1, Function.update_apply])
        have hmem : update (update s1 ctr (1 :: encNat q)) tmp (List.replicate (k + (acc + 1)) 1) =
            update (update s0 ctr (1 :: encNat q)) tmp (List.replicate (k + 1 + acc) 1) := by
          funext j
          by_cases hj2 : j = tmp
          · subst hj2; simp [s1, Function.update_apply, show k + (acc + 1) = k + 1 + acc by omega]
          · by_cases hj1 : j = ctr
            · subst hj1; simp [s1, Function.update_apply, hj2]
            · simp [s1, Function.update_apply, hj1, hj2]
        rw [hmem] at hih
        have hcond : eIsZero (s0 ctr).head? = true := by rw [h0]; rfl
        refine (Eval.more hcond (e_drop.seq e_put) hih).mono ?_; omega
  have e1 := hloop e 0 s (hctr.trans hbits) (by simp [htmp])
  let s1 := update (update s ctr (1 :: encNat q)) tmp (List.replicate e 1)
  have hs1_ctr : s1 ctr = 1 :: encNat q := by simp [s1, Function.update_apply, hne, hne.symm]
  have e2 : Eval (.drop ctr) s1 (update s1 ctr (encNat q)) 1 := by
    simpa [hs1_ctr] using Eval.drop s1 ctr
  let s2 := update s1 ctr (encNat q)
  have hs2_ctr : s2 ctr = encNat q := by simp [s2]
  have hs2_tmp : s2 tmp = List.replicate e 1 := by simp [s2, s1, Function.update_apply, hne, hne.symm]
  have e3 : Eval (.cond ctr eIsSome (.put ctr [0]) (.put ctr []))
      s2 (update s2 ctr (if q = 0 then [] else 0 :: encNat q)) 2 := by
    by_cases hq0 : q = 0
    · subst hq0
      have hnone : eIsSome (s2 ctr).head? = false := by simp [hs2_ctr, encNat_zero, eIsSome]
      have ep : Eval (.put ctr []) s2 (update s2 ctr ([] ++ s2 ctr)) 1 := Eval.put s2 ctr []
      simpa [hs2_ctr, encNat_zero] using Eval.no hnone ep
    · have hne_nil := encNat_ne_nil q hq0
      cases hqcons : encNat q with
      | nil => exact absurd hqcons hne_nil
      | cons b bs =>
          have hsome : eIsSome (s2 ctr).head? = true := by simp [hs2_ctr, hqcons, eIsSome]
          have ep : Eval (.put ctr [0]) s2 (update s2 ctr ([0] ++ s2 ctr)) 1 := Eval.put s2 ctr [0]
          simpa [hs2_ctr, hq0, hqcons] using Eval.yes hsome ep
  let s3 := update s2 ctr (if q = 0 then [] else 0 :: encNat q)
  have hs3_tmp : s3 tmp = List.replicate e 1 := by simp [s3, hs2_tmp, Function.update_apply, hne, hne.symm]
  have hs3_ctr : s3 ctr = (if q = 0 then [] else 0 :: encNat q) := by simp [s3]
  have e4 := eval_drain1 tmp ctr hne.symm (fun a => [a]) s3
  have hlen_tmp : (s3 tmp).length = e := by simp [hs3_tmp]
  have hfinal_mem :
      update (update s3 tmp []) ctr ((s3 tmp).reverse.flatMap (fun a => [a]) ++ s3 ctr) =
        update s ctr (encNat m) := by
    funext j
    by_cases hj1 : j = ctr
    · subst hj1
      have hm_eq : encNat m =
          (List.replicate e 1) ++ (if q = 0 then [] else 0 :: encNat q) := by
        by_cases hq0 : q = 0
        · subst hq0
          have hm' : m = 2 ^ e - 1 := by omega
          rw [hm', encNat_pred_zero e]; simp
        · have hm' : m = (2 * q + 1) * 2 ^ e - 1 := by omega
          rw [hm', encNat_pred_pos q e hq0]; simp [hq0]
      simp [hm_eq, hs3_tmp, hs3_ctr, Function.update_apply]
    · by_cases hj2 : j = tmp
      · subst hj2; simp [htmp, Function.update_apply, hj1]
      · simp [s3, s2, s1, Function.update_apply, hj1, hj2]
  rw [hfinal_mem, hlen_tmp] at e4
  refine (e1.seq (e2.seq (e3.seq e4))).mono ?_; omega

private def expand2dCmd : Cmd EReg :=
  .seq (.put eCtr [0])
    (.seq
      (.loop eCtr eIsZero
        (.seq (.drop eIO)
          (.cond eIO eIsThree
            (.seq (.drop eCtr) (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else [])))
            (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else if j = eScr then [a] else [])))))
      (.seq (.drain eScr (fun j a => if j = eCtr then [a] else []))
        (.seq (.put ePad [0])
          (.seq
            (.loop eCtr eIsSome
              (.seq (eDecr eCtr eScr)
                (.seq (.drain ePad (fun j _ => if j = eScr then [0, 0] else []))
                  (.drain eScr (fun j a => if j = ePad then [a] else [])))))
            (.seq (.drain eTmp (fun j a => if j = eIO then [a] else []))
              (.seq (.put eIO [1])
                (.drain ePad (fun j a => if j = eIO then [a] else []))))))))

noncomputable def expand2dMachine : Machine := compiled eIO expand2dCmd

private def eMem (x0 x1 x2 x3 x4 : Word) (j : EReg) : Word :=
  match j.1 with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => x4

@[simp] private lemma eMem_0 (x0 x1 x2 x3 x4 : Word) : eMem x0 x1 x2 x3 x4 eIO = x0 := rfl
@[simp] private lemma eMem_1 (x0 x1 x2 x3 x4 : Word) : eMem x0 x1 x2 x3 x4 eCtr = x1 := rfl
@[simp] private lemma eMem_2 (x0 x1 x2 x3 x4 : Word) : eMem x0 x1 x2 x3 x4 ePad = x2 := rfl
@[simp] private lemma eMem_3 (x0 x1 x2 x3 x4 : Word) : eMem x0 x1 x2 x3 x4 eTmp = x3 := rfl
@[simp] private lemma eMem_4 (x0 x1 x2 x3 x4 : Word) : eMem x0 x1 x2 x3 x4 eScr = x4 := rfl
@[simp] private lemma eUpd_0 (x0 x1 x2 x3 x4 y : Word) : update (eMem x0 x1 x2 x3 x4) eIO y = eMem y x1 x2 x3 x4 := by funext j; fin_cases j <;> rfl
@[simp] private lemma eUpd_1 (x0 x1 x2 x3 x4 y : Word) : update (eMem x0 x1 x2 x3 x4) eCtr y = eMem x0 y x2 x3 x4 := by funext j; fin_cases j <;> rfl
@[simp] private lemma eUpd_2 (x0 x1 x2 x3 x4 y : Word) : update (eMem x0 x1 x2 x3 x4) ePad y = eMem x0 x1 y x3 x4 := by funext j; fin_cases j <;> rfl
@[simp] private lemma eUpd_3 (x0 x1 x2 x3 x4 y : Word) : update (eMem x0 x1 x2 x3 x4) eTmp y = eMem x0 x1 x2 y x4 := by funext j; fin_cases j <;> rfl
@[simp] private lemma eUpd_4 (x0 x1 x2 x3 x4 y : Word) : update (eMem x0 x1 x2 x3 x4) eScr y = eMem x0 x1 x2 x3 y := by funext j; fin_cases j <;> rfl

private lemma eMem_single (x : Word) : singleWord eIO x = eMem x [] [] [] [] := by
  funext j; fin_cases j <;> rfl

private lemma eval_scan_prefix (tail : Word) :
    ∀ (dW accT accS : Word), (3 : Sym) ∉ dW →
      Eval
        (.loop eCtr eIsZero
          (.seq (.drop eIO)
            (.cond eIO eIsThree
              (.seq (.drop eCtr) (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else [])))
              (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else if j = eScr then [a] else [])))))
        (eMem (dW.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail) [0] [] accT accS)
        (eMem tail [] []
          (3 :: 0 :: (dW.reverse.flatMap (fun s => [s, 0]) ++ accT))
          (dW.reverse ++ accS))
        (4 * dW.length + 6) := by
  intro dW
  induction dW with
  | nil =>
      intro accT accS _
      have e_drop : Eval (.drop eIO) (eMem (0 :: 3 :: tail) [0] [] accT accS)
          (eMem (3 :: tail) [0] [] accT accS) 1 := by
        simpa using Eval.drop (eMem (0 :: 3 :: tail) [0] [] accT accS) eIO
      have e_dc : Eval (.drop eCtr) (eMem (3 :: tail) [0] [] accT accS)
          (eMem (3 :: tail) [] [] accT accS) 1 := by
        simpa using Eval.drop (eMem (3 :: tail) [0] [] accT accS) eCtr
      have e_pop := eval_pop1_1 eIO eTmp (by decide) (fun a => [a, 0])
        (eMem (3 :: tail) [] [] accT accS) 3 tail rfl
      simp only [eMem_3, eUpd_0, eUpd_3] at e_pop
      have e_yes : Eval (.cond eIO eIsThree
          (.seq (.drop eCtr) (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else [])))
          (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else if j = eScr then [a] else [])))
          (eMem (3 :: tail) [0] [] accT accS) (eMem tail [] [] (3 :: 0 :: accT) accS) 3 := by
        refine (Eval.yes (by rfl) (e_dc.seq e_pop)).mono ?_; omega
      have e_stop := Eval.stop (r := eCtr) (p := eIsZero)
        (a := .seq (.drop eIO)
          (.cond eIO eIsThree
            (.seq (.drop eCtr) (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else [])))
            (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else if j = eScr then [a] else []))))
        (s := eMem tail [] [] (3 :: 0 :: accT) accS) (by rfl)
      refine (Eval.more (by rfl) (e_drop.seq e_yes) e_stop).mono ?_; simp
  | cons a tl ih =>
      intro accT accS hdW
      have ha3 : a ≠ 3 := fun h => hdW (h ▸ List.mem_cons_self)
      have htl3 : (3 : Sym) ∉ tl := fun h => hdW (List.mem_cons_of_mem _ h)
      have h_eq : (a :: tl).flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail =
          0 :: a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail) := by simp
      rw [h_eq]
      have e_drop : Eval (.drop eIO)
          (eMem (0 :: a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail)) [0] [] accT accS)
          (eMem (a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail)) [0] [] accT accS) 1 := by
        simpa using Eval.drop (eMem (0 :: a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail)) [0] [] accT accS) eIO
      have e_pop := eval_pop1_2 eIO eTmp eScr (by decide) (by decide) (by decide)
        (fun x => [x, 0]) (fun x => [x])
        (eMem (a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail)) [0] [] accT accS)
        a (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail) rfl
      simp only [eMem_3, eMem_4, eUpd_0, eUpd_3, eUpd_4, List.cons_append, List.nil_append] at e_pop
      have hnot3 : eIsThree (a :: (tl.flatMap (fun s => [0, s]) ++ 0 :: 3 :: tail)).head? = false := by
        simp [eIsThree, ha3]
      have e_no := Eval.no (r := eIO) (p := eIsThree)
        (a := .seq (.drop eCtr) (.pop1 eIO (fun j a => if j = eTmp then [a, 0] else []))) hnot3 e_pop
      have e_ih := ih (a :: 0 :: accT) (a :: accS) htl3
      have hrw1 : (tl.reverse.flatMap (fun s => [s, 0])) ++ (a :: 0 :: accT) =
          ((a :: tl).reverse.flatMap (fun s => [s, 0])) ++ accT := by
        simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
      have hrw2 : tl.reverse ++ (a :: accS) = (a :: tl).reverse ++ accS := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrw1, hrw2] at e_ih
      refine (Eval.more (by rfl) (e_drop.seq e_no) e_ih).mono ?_; simp; omega

private lemma eval_double_loop (ioWord tScr : Word) :
    ∀ (m i : ℕ),
      Eval
        (.loop eCtr eIsSome
          (.seq (eDecr eCtr eScr)
            (.seq (.drain ePad (fun j _ => if j = eScr then [0, 0] else []))
              (.drain eScr (fun j a => if j = ePad then [a] else [])))))
        (eMem ioWord (encNat m) (List.replicate (2 ^ i) 0) tScr [])
        (eMem ioWord [] (List.replicate (2 ^ (i + m)) 0) tScr [])
        (m * (4 * (encNat m).length + 3 * 2 ^ (i + m) + 9) + 1) := by
  intro m
  induction m with
  | zero =>
      intro i
      simpa [encNat_zero] using Eval.stop (a := _) (r := eCtr) (p := eIsSome) (by simp [encNat_zero, eIsSome])
  | succ m ih =>
      intro i
      have e_dec := eval_eDecr eCtr eScr (by decide) m
        (eMem ioWord (encNat (m + 1)) (List.replicate (2 ^ i) 0) tScr []) rfl rfl
      simp only [eUpd_1] at e_dec
      have e_d1 := eval_drain1 ePad eScr (by decide) (fun _ => [0, 0])
        (eMem ioWord (encNat m) (List.replicate (2 ^ i) 0) tScr [])
      have hf1 : ((List.replicate (2 ^ i) (0 : Sym)).reverse.flatMap (fun _ => [(0 : Sym), 0])) =
          List.replicate (2 * 2 ^ i) 0 := by
        have aux : ∀ k : ℕ, (List.replicate k (0 : Sym)).flatMap (fun _ => [(0 : Sym), 0]) =
            List.replicate (2 * k) 0 := fun k => by
          induction k with
          | zero => simp
          | succ k ihk =>
              simp [List.replicate_succ, ihk, show 2 * (k + 1) = (2 * k) + 1 + 1 by omega]
        rw [List.reverse_replicate]
        exact aux (2 ^ i)
      simp only [eMem_2, eMem_4, List.length_replicate, hf1, List.append_nil, eUpd_2, eUpd_4,
        show 2 * 2 ^ i = 2 ^ (i + 1) by rw [pow_succ']] at e_d1
      have e_d2 := eval_drain1 eScr ePad (by decide) (fun a => [a])
        (eMem ioWord (encNat m) [] tScr (List.replicate (2 ^ (i + 1)) 0))
      have hf2 : ∀ l : Word, l.flatMap (fun a => [a]) = l := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ h => simp [h]
      simp only [eMem_4, eMem_2, List.length_replicate, hf2, List.reverse_replicate, List.append_nil,
        eUpd_4, eUpd_2] at e_d2
      have e_ih := ih (i + 1)
      rw [show i + 1 + m = i + (m + 1) by omega] at e_ih
      have hne : encNat (m + 1) ≠ [] := encNat_ne_nil _ (by omega)
      have hcond : eIsSome (eMem ioWord (encNat (m + 1)) (List.replicate (2 ^ i) 0) tScr [] eCtr).head? = true := by
        cases hc : encNat (m + 1) with
        | nil => exact absurd hc hne
        | cons _ _ => simp [eIsSome, hc]
      have hlen_m : (encNat m).length ≤ (encNat (m + 1)).length := by
        rw [encNat_length_eq_size, encNat_length_eq_size]
        exact Nat.size_le_size (by omega)
      have hmul_le : m * (4 * (encNat m).length + 3 * 2 ^ (i + 1 + m) + 9) ≤
          m * (4 * (encNat (m + 1)).length + 3 * 2 ^ (i + (m + 1)) + 9) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [show i + 1 + m = i + (m + 1) by omega]
        omega
      have h2i_le : 2 ^ i ≤ 2 ^ (i + (m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2i1_le : 2 * 2 ^ i ≤ 2 ^ (i + (m + 1)) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      refine (Eval.more hcond (e_dec.seq (e_d1.seq e_d2)) e_ih).mono ?_
      have hg : m * (4 * (encNat m).length + 3 * 2 ^ (i + (m + 1)) + 9) ≤
          m * (4 * (encNat (m + 1)).length + 3 * 2 ^ (i + (m + 1)) + 9) :=
        Nat.mul_le_mul_left _ (by omega)
      have hh : (m + 1) * (4 * (encNat (m + 1)).length + 3 * 2 ^ (i + (m + 1)) + 9) =
          m * (4 * (encNat (m + 1)).length + 3 * 2 ^ (i + (m + 1)) + 9) +
            (4 * (encNat (m + 1)).length + 3 * 2 ^ (i + (m + 1)) + 9) := Nat.succ_mul _ _
      rw [hh]
      omega

private lemma rev_flatMap_pair0 (w : Word) :
    (w.reverse.flatMap (fun s => [s, (0 : Sym)])).reverse = w.flatMap (fun s => [(0 : Sym), s]) := by
  induction w with
  | nil => simp
  | cons a tl ih =>
      simp [List.reverse_cons, List.flatMap_append, List.reverse_append, ih]

theorem expand2d_runs :
    let frame := fun (x y : List Sym) => x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y
    ∀ (d : ℕ) (rest y : Word),
      let ctx := encNat d ++ 3 :: rest
      RunsWithin expand2dMachine (frame ctx y) (List.replicate (2 ^ d) 0 ++ 1 :: frame ctx y)
        ((ctx.length + 2 ^ d + 2) ^ 5) := by
  intro frame d rest y ctx
  let dW := encNat d
  have hframe : frame ctx y = dW.flatMap (fun s => [0, s]) ++ 0 :: 3 :: frame rest y := by
    simp [frame, ctx, dW, List.flatMap_append, List.append_assoc]
  have e0 : Eval (.put eCtr [0]) (eMem (frame ctx y) [] [] [] [])
      (eMem (frame ctx y) [0] [] [] []) 1 := by
    simpa using Eval.put (eMem (frame ctx y) [] [] [] []) eCtr [0]
  have e1 := eval_scan_prefix (frame rest y) dW [] [] (three_not_mem_encNat d)
  rw [← hframe] at e1
  simp only [List.append_nil] at e1
  let tTmp := 3 :: 0 :: dW.reverse.flatMap (fun s => [s, 0])
  have e2 := eval_drain1 eScr eCtr (by decide) (fun a => [a])
    (eMem (frame rest y) [] [] tTmp dW.reverse)
  have hf2 : ∀ l : Word, l.flatMap (fun a => [a]) = l := fun l => by
    induction l with | nil => rfl | cons _ _ h => simp [h]
  simp only [eMem_4, eMem_1, hf2, List.reverse_reverse, List.append_nil, eUpd_4, eUpd_1] at e2
  have e3 : Eval (.put ePad [0]) (eMem (frame rest y) dW [] tTmp [])
      (eMem (frame rest y) dW [0] tTmp []) 1 := by
    simpa using Eval.put (eMem (frame rest y) dW [] tTmp []) ePad [0]
  have e4 := eval_double_loop (frame rest y) tTmp d 0
  simp only [pow_zero, Nat.zero_add, List.replicate_one] at e4
  have e5 := eval_drain1 eTmp eIO (by decide) (fun a => [a])
    (eMem (frame rest y) [] (List.replicate (2 ^ d) 0) tTmp [])
  have hrev_tmp : tTmp.reverse ++ frame rest y = frame ctx y := by
    dsimp [tTmp]
    rw [List.reverse_cons, List.reverse_cons, rev_flatMap_pair0, hframe]
    simp [List.append_assoc]
  have htTmp_len : tTmp.length = 2 * dW.length + 2 := by
    simp [tTmp, List.length_flatMap]; ring
  simp only [eMem_3, eMem_0, hf2, hrev_tmp, htTmp_len, eUpd_3, eUpd_0] at e5
  have e6 : Eval (.put eIO [1]) (eMem (frame ctx y) [] (List.replicate (2 ^ d) 0) [] [])
      (eMem (1 :: frame ctx y) [] (List.replicate (2 ^ d) 0) [] []) 1 := by
    simpa using Eval.put (eMem (frame ctx y) [] (List.replicate (2 ^ d) 0) [] []) eIO [1]
  have e7 := eval_drain1 ePad eIO (by decide) (fun a => [a])
    (eMem (1 :: frame ctx y) [] (List.replicate (2 ^ d) 0) [] [])
  simp only [eMem_2, eMem_0, List.length_replicate, List.reverse_replicate, hf2, eUpd_2, eUpd_0] at e7
  have eall := e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))))
  rw [← eMem_single, ← eMem_single] at eall
  refine runsWithin_of_eval eall ?_
  have hd_le_ctx : dW.length ≤ ctx.length := by
    simp only [ctx, dW, List.length_append, List.length_cons, List.length_nil]
    omega
  have hd_le_2d : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  set B : ℕ := ctx.length + 2 ^ d + 2
  have hB_ge4 : 4 ≤ B := by
    have h1 : 1 ≤ ctx.length := by simp [ctx]; omega
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hstep_nat :
      1 + (4 * dW.length + 6 + ((dW.reverse.length + 1) + (1 +
        ((d * (4 * (encNat d).length + 3 * 2 ^ d + 9) + 1) + ((2 * dW.length + 2 + 1) +
        (1 + (2 ^ d + 1))))))) + 1 ≤
      B ^ 5 := by
    have hdB : d ≤ B := by omega
    have hdwB : dW.length ≤ B := by omega
    have h2dB : 2 ^ d ≤ B := by omega
    have hmul : d * (4 * (encNat d).length + 3 * 2 ^ d + 9) ≤ B * (4 * B + 3 * B + 9 * B) := by
      refine Nat.mul_le_mul hdB ?_
      dsimp only [dW] at hdwB
      nlinarith
    have h_lin : 1 + (4 * dW.length + 6 + ((dW.reverse.length + 1) + (1 +
        ((d * (4 * (encNat d).length + 3 * 2 ^ d + 9) + 1) + ((2 * dW.length + 2 + 1) +
        (1 + (2 ^ d + 1))))))) + 1 ≤ 16 * B ^ 2 + 8 * B + 18 := by
      have hmul' : d * (4 * (encNat d).length + 3 * 2 ^ d + 9) ≤ 16 * B ^ 2 := by
        calc d * (4 * (encNat d).length + 3 * 2 ^ d + 9) ≤ B * (4 * B + 3 * B + 9 * B) := hmul
          _ = 16 * B ^ 2 := by ring
      have hdw : dW.length = (encNat d).length := rfl
      simp only [List.length_reverse]
      omega
    have h16 : 16 ≤ B ^ 2 := by nlinarith
    have hB2_16 : 16 * B ^ 2 ≤ B ^ 4 := by
      calc 16 * B ^ 2 ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_right _ h16
        _ = B ^ 4 := by ring
    have hlin_le : 8 * B + 18 ≤ B ^ 4 := by
      have h64 : 64 ≤ B ^ 3 := by nlinarith
      nlinarith
    have h45 : 2 * B ^ 4 ≤ B ^ 5 := by
      calc 2 * B ^ 4 ≤ B * B ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ 5 := by ring
    omega
  exact_mod_cast hstep_nat

end Expand2dMachine

/-! ### 2. Bool-alphabet TM2 to `Sym`-alphabet `IntConeFPT.Machine` bridge -/

end IntConeFPT.Lemma6RoundProof

end PadMachine


section Toolkit

namespace MergeW

open Turing Turing.MultiTapeTM
open Encoding (encRat)

def rows (x : List Bool) : List (List Bool) := Cslib.BitString.listRows (x.length / 2) 2 x

@[fun_prop]
theorem rows_pt : ComputableInPolyTime rows encBits (encList encBits) := by
  unfold rows
  fun_prop

def lowBits (t : List Bool) : List Bool := (rows t).map (fun r => r.getD 1 false)

@[fun_prop]
theorem lowBits_pt : ComputableInPolyTime lowBits encBits encBits := by
  unfold lowBits
  have := rows_pt
  fun_prop

def natOf (t : List Bool) : ℕ := ofBits (lowBits t)

@[fun_prop]
theorem natOf_pt : ComputableInPolyTime natOf encBits encNat := by
  unfold natOf
  exact (ComputableTidilyInPolyTime.bitsToNat).computableInPolyTime.comp lowBits_pt

def sepIdx (rs : List (List Bool)) : ℕ := @List.idxOf _ instBEqOfDecidableEq [true, false] rs

def sgnOf (t : List Bool) : Bool := ((rows t).headD []).getD 1 false

@[fun_prop]
theorem sgnOf_pt : ComputableInPolyTime sgnOf encBits encBool := by
  unfold sgnOf
  have := rows_pt
  fun_prop

theorem idx_pt : ComputableTidilyInPolyTime (fun t => sepIdx (rows t)) encBits encUnary := by
  unfold sepIdx
  exact .idxOfWithInput rows_pt.tidy (ComputableInPolyTime.const _).tidy

theorem low_pt : ComputableTidilyInPolyTime (fun p : List Bool × List Bool => p.2.getD 1 false)
    (encPair encBits encBits) encBool :=
  (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getD 1 false)
    (encPair encBits encBits) encBool).tidy

def numBits (t : List Bool) : List Bool :=
  (((rows t).take (sepIdx (rows t))).tail).map (fun r => r.getD 1 false)

@[fun_prop]
theorem numBits_pt : ComputableInPolyTime numBits encBits encBits := by
  unfold numBits
  have htake := ComputableTidilyInPolyTime.listTakeWithInput rows_pt.tidy idx_pt
  have htail := (ComputableTidilyInPolyTime.listTail encBits).comp htake
  exact (ComputableTidilyInPolyTime.mapToBitsWithInput (f := fun _ r => r.getD 1 false) htail
    low_pt).computableInPolyTime

def denBits (t : List Bool) : List Bool :=
  ((rows t).drop (sepIdx (rows t) + 1)).map (fun r => r.getD 1 false)

@[fun_prop]
theorem denBits_pt : ComputableInPolyTime denBits encBits encBits := by
  unfold denBits
  have hdrop := ComputableTidilyInPolyTime.listDropWithInput rows_pt.tidy
    (count := fun t => sepIdx (rows t) + 1)
    (by have := idx_pt.computableInPolyTime; fun_prop : ComputableInPolyTime
      (fun t => sepIdx (rows t) + 1) encBits encUnary).tidy
  exact (ComputableTidilyInPolyTime.mapToBitsWithInput (f := fun _ r => r.getD 1 false) hdrop
    low_pt).computableInPolyTime

@[fun_prop]
theorem ofBits_pt : ComputableInPolyTime ofBits encBits encNat :=
  (ComputableTidilyInPolyTime.bitsToNat).computableInPolyTime

@[fun_prop]
theorem natBits_pt : ComputableInPolyTime Nat.bits encNat encBits :=
  (ComputableTidilyInPolyTime.natBits).computableInPolyTime

def ratOf (t : List Bool) : ℚ :=
  (if sgnOf t then -((ofBits (numBits t) : ℕ) : ℚ) else ((ofBits (numBits t) : ℕ) : ℚ)) /
    ((ofBits (denBits t) : ℕ) : ℚ)

@[fun_prop]
theorem ratOf_pt : ComputableInPolyTime ratOf encBits encRat := by
  unfold ratOf
  fun_prop

def natTok (n : ℕ) : List Bool := (Nat.bits n).flatMap (fun b => [false, b])

@[fun_prop]
theorem natTok_pt : ComputableInPolyTime natTok encNat encBits := by
  unfold natTok
  have hl : ComputableTidilyInPolyTime Nat.bits encNat (encList encBool) :=
    ComputableTidilyInPolyTime.bitsToList.comp ComputableTidilyInPolyTime.natBits
  exact (ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ b => [false, b]) hl
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × Bool => [false, p.2])
      (encPair encNat encBool) encBits).tidy).computableInPolyTime

def ratTok (q : ℚ) : List Bool :=
  [false, decide (q.num < 0)] ++ natTok q.num.natAbs ++ [true, false] ++ natTok q.den

@[fun_prop]
theorem ratTok_pt : ComputableInPolyTime ratTok encRat encBits := by
  unfold ratTok
  have h1 : ComputableInPolyTime (fun q : ℚ => [false, decide (q.num < 0)]) encRat encBits := by
    have : ComputableInPolyTime (fun q : ℚ => decide (q.num < 0)) encRat encBool :=
      ComputableTidilyInPolyTime.intBin_isNeg.computableInPolyTime.comp ComputableInPolyTime.rat_num
    fun_prop
  have h2 : ComputableInPolyTime (fun q : ℚ => natTok q.num.natAbs) encRat encBits :=
    natTok_pt.comp (ComputableTidilyInPolyTime.intBin_natAbs.computableInPolyTime.comp ComputableInPolyTime.rat_num)
  have h3 : ComputableInPolyTime (fun q : ℚ => natTok q.den) encRat encBits :=
    natTok_pt.comp ComputableInPolyTime.rat_den
  have h4 : ComputableInPolyTime (fun q : ℚ => [false, decide (q.num < 0)] ++ natTok q.num.natAbs)
      encRat encBits := (ComputableTidilyInPolyTime.bitsAppend h1.tidy h2.tidy).computableInPolyTime
  have h5 : ComputableInPolyTime (fun q : ℚ => [false, decide (q.num < 0)] ++ natTok q.num.natAbs ++ [true, false])
      encRat encBits := (ComputableTidilyInPolyTime.bitsAppend h4.tidy (ComputableInPolyTime.const _).tidy).computableInPolyTime
  exact (ComputableTidilyInPolyTime.bitsAppend h5.tidy h3.tidy).computableInPolyTime

def splitStep (st : List Bool × List (List Bool)) (r : List Bool) : List Bool × List (List Bool) :=
  if r = [true, true] then ([], st.2 ++ [st.1]) else (st.1 ++ r, st.2)

def tokens (x : List Bool) : List (List Bool) := ((rows x).foldl splitStep ([], [])).2

@[fun_prop]
theorem tokens_pt : ComputableInPolyTime tokens encBits (encList encBits) := by
  unfold tokens
  have h : ComputableInPolyTime (fun x : List Bool => (rows x).foldl splitStep ([], []))
      encBits (encPair encBits (encList encBits)) := by
    refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ : List Bool => ()) (step := fun _ => splitStep) (encP := encUnit) (encA := encBits) (encL := encList encBits)
      (growth := fun _ => 4) ?_ rows_pt.tidy ?_ ?_ ?_ ?_)
    · exact (ComputableInPolyTime.const ()).tidy
    · exact (by fun_prop : ComputableInPolyTime (fun _ : List Bool => (([], []) : List Bool × List (List Bool))) encBits (encPair encBits (encList encBits))).tidy
    · exact (by unfold splitStep; fun_prop : ComputableInPolyTime (fun p : (Unit × (List Bool × List (List Bool))) × List Bool => splitStep p.1.2 p.2) (encPair (encPair encUnit (encPair encBits (encList encBits))) encBits) (encPair encBits (encList encBits))).tidy
    · exact PolyBounded.of_forall_le 4 0 (fun _ => by simp)
    · intro x st r hr
      have hlen : r.length = 2 := Cslib.BitString.length_of_mem_listRows hr
      unfold splitStep
      split_ifs <;> simp [length_encPair, length_encList, hlen] <;> omega
  fun_prop

abbrev Toks := List (List Bool)

def serialize (ts : Toks) : List Bool := ts.flatMap fun t => t ++ [true, true]

@[fun_prop]
theorem serialize_pt : ComputableInPolyTime serialize (encList encBits) encBits := by
  unfold serialize
  exact (ComputableTidilyInPolyTime.flatMapToBitsWithInput (list := fun ts : Toks => ts)
    (f := fun _ t => t ++ [true, true]) (ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun p : Toks × List Bool => p.2 ++ [true, true])
      (encPair (encList encBits) encBits) encBits).tidy).computableInPolyTime

open Turing Turing.MultiTapeTM

abbrev Sym := OnlineCRS.Combine.Sym
abbrev sNat := OnlineCRS.Combine.encNat
abbrev sInt := OnlineCRS.Combine.encInt
abbrev sRat := OnlineCRS.Combine.encRat

def pair (s : Sym) : List Bool := [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]
def bits (w : List Sym) : List Bool := w.flatMap pair

@[simp] lemma bits_nil : bits [] = [] := rfl
@[simp] lemma bits_cons (s : Sym) (w : List Sym) : bits (s :: w) = pair s ++ bits w := rfl
@[simp] lemma bits_append (u v : List Sym) : bits (u ++ v) = bits u ++ bits v := by
  simp [bits, List.flatMap_append]
lemma bits_length (w : List Sym) : (bits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [pair, ih]; omega

lemma rows_bits (w : List Sym) : rows (bits w) = w.map pair := by
  unfold rows
  rw [bits_length, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.length_cons, bits_cons, Cslib.BitString.listRows_succ_append _ _ (by simp [pair]), ih]
    rfl

lemma pair_ne_three {s : Sym} (h : s ≠ 3) : pair s ≠ [true, true] := by
  fin_cases s <;> simp_all [pair]

lemma pair_three : pair (3 : Sym) = [true, true] := by decide

lemma foldl_tok (t : List Sym) (ht : (3 : Sym) ∉ t) (c : List Bool) (D : List (List Bool)) :
    (t.map pair).foldl splitStep (c, D) = (c ++ bits t, D) := by
  induction t generalizing c with
  | nil => simp
  | cons s t ih =>
    have hs : s ≠ 3 := fun h => ht (by simp [h])
    have ht' : (3 : Sym) ∉ t := fun h => ht (by simp [h])
    rw [List.map_cons, List.foldl_cons]
    have : splitStep (c, D) (pair s) = (c ++ pair s, D) := by
      simp [splitStep, pair_ne_three hs]
    rw [this, ih ht']
    simp [List.append_assoc]

lemma foldl_toks (ts : List (List Sym)) (hts : ∀ t ∈ ts, (3 : Sym) ∉ t) (D : List (List Bool)) :
    ((ts.flatMap fun t => t ++ [3]).map pair).foldl splitStep ([], D) = ([], D ++ ts.map bits) := by
  induction ts generalizing D with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, List.map_append, List.foldl_append,
      foldl_tok t (hts t (by simp))]
    have : splitStep ([] ++ bits t, D) (pair 3) = ([], D ++ [bits t]) := by
      simp [splitStep, pair_three]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, this]
    rw [ih (fun t' h => hts t' (by simp [h]))]
    simp [List.append_assoc]

theorem tokens_bits (ts : List (List Sym)) (hts : ∀ t ∈ ts, (3 : Sym) ∉ t) :
    tokens (bits (ts.flatMap fun t => t ++ [3])) = ts.map bits := by
  unfold tokens
  rw [rows_bits, foldl_toks ts hts]
  simp

theorem serialize_bits (ts : List (List Sym)) :
    serialize (ts.map bits) = bits (ts.flatMap fun t => t ++ [3]) := by
  unfold serialize
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, bits_append, ih]
    simp [bits, pair_three]

lemma encodeNat_bit1 (n : ℕ) : Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  rw [show 2 * n + 1 = ((n : Num).bit1 : ℕ) by simp [Num.cast_bit1, add_comm]]
  simp only [Computability.encodeNat, Num.of_to_nat]
  cases hn : (n : Num) with
  | zero => simp [Num.bit1, Computability.encodeNum, Computability.encodePosNum]
  | pos p => simp [Num.bit1, Computability.encodeNum, Computability.encodePosNum]

lemma encodeNat_bit0 (n : ℕ) (hn : n ≠ 0) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  obtain ⟨m, hm⟩ : ∃ m : Num, (m : ℕ) = n := ⟨n, Num.to_of_nat n⟩
  subst n
  rw [← Num.cast_bit0]
  simp only [Computability.encodeNat, Num.of_to_nat]
  cases m with
  | zero => exact (hn rfl).elim
  | pos _ => rfl

lemma encodeNat_eq_bits : ∀ n : ℕ, Computability.encodeNat n = n.bits := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : m ≠ 0 := by omega
        rw [encodeNat_bit0 m hm, ih m (by omega)]
        have := Nat.bit0_bits m hm
        simpa [Nat.bit] using this.symm
      · rw [encodeNat_bit1 m, ih m (by omega)]
        have := Nat.bit1_bits m
        simpa [Nat.bit] using this.symm

lemma ofBits_bits' (n : ℕ) : ofBits n.bits = n := Nat.foldr_bit_bits n

def lo (s : Sym) : Bool := decide (s.1 % 2 = 1)

lemma pair_getD (s : Sym) : (pair s).getD 1 false = lo s := rfl

lemma pair_bit (b : Bool) : pair (OnlineCRS.Combine.bit b) = [false, b] := by
  cases b <;> decide

lemma bits_sNat (n : ℕ) : bits (sNat n) = natTok n := by
  simp only [sNat, OnlineCRS.Combine.encNat, natTok, encodeNat_eq_bits, bits, List.flatMap_map]
  congr 1
  funext b
  exact pair_bit b

lemma lowBits_bits (w : List Sym) : lowBits (bits w) = w.map lo := by
  unfold lowBits
  rw [rows_bits, List.map_map]
  rfl

lemma lo_bit (b : Bool) : lo (OnlineCRS.Combine.bit b) = b := by cases b <;> decide

theorem natOf_bits (n : ℕ) : natOf (bits (sNat n)) = n := by
  unfold natOf
  rw [lowBits_bits]
  simp only [sNat, OnlineCRS.Combine.encNat, List.map_map]
  rw [show (lo ∘ OnlineCRS.Combine.bit) = id from funext lo_bit, List.map_id, encodeNat_eq_bits,
    ofBits_bits']

lemma bits_sRat (q : ℚ) : bits (sRat q) = ratTok q := by
  simp only [sRat, OnlineCRS.Combine.encRat, OnlineCRS.Combine.encInt, ratTok, bits_append, bits_cons,
    bits_nil, pair_bit, List.append_nil]
  rw [show bits (OnlineCRS.Combine.encNat q.num.natAbs) = natTok q.num.natAbs from bits_sNat _,
    show bits (OnlineCRS.Combine.encNat q.den) = natTok q.den from bits_sNat _]
  simp [pair, List.append_assoc]

lemma natRows_sep (n : ℕ) : ([true, false] : List Bool) ∉ (sNat n).map pair := by
  simp only [sNat, OnlineCRS.Combine.encNat, List.map_map, List.mem_map, Function.comp_apply, not_exists,
    not_and]
  intro b _
  rw [pair_bit]
  simp

lemma sepIdx_cons_ne {r : List Bool} {rs : List (List Bool)} (h : r ≠ [true, false]) :
    sepIdx (r :: rs) = sepIdx rs + 1 := by
  unfold sepIdx
  exact @List.idxOf_cons_ne (List Bool) instBEqOfDecidableEq inferInstance _ _ rs h

lemma sepIdx_cons_self (rs : List (List Bool)) : sepIdx ([true, false] :: rs) = 0 := by
  unfold sepIdx
  exact @List.idxOf_cons_eq (List Bool) instBEqOfDecidableEq inferInstance _ _ rs rfl

lemma sepIdx_append (l r : List (List Bool)) (h : ([true, false] : List Bool) ∉ l) :
    sepIdx (l ++ [true, false] :: r) = l.length := by
  induction l with
  | nil => exact sepIdx_cons_self r
  | cons a l ih =>
    rw [List.cons_append, sepIdx_cons_ne (fun h' => h (by simp [h'])),
      ih (fun h' => h (by simp [h'])), List.length_cons]

theorem ratOf_bits (q : ℚ) : ratOf (bits (sRat q)) = q := by
  have hrows : rows (bits (sRat q)) =
      [false, decide (q.num < 0)] :: ((sNat q.num.natAbs).map pair ++ [true, false] :: (sNat q.den).map pair) := by
    rw [rows_bits]
    simp only [sRat, OnlineCRS.Combine.encRat, OnlineCRS.Combine.encInt, List.map_append, List.map_cons,
      List.map_nil, pair_bit, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hidx : sepIdx (rows (bits (sRat q))) = (sNat q.num.natAbs).length + 1 := by
    rw [hrows, sepIdx_cons_ne (by simp), sepIdx_append _ _ (natRows_sep _)]
    simp
  have hnum : ofBits (numBits (bits (sRat q))) = q.num.natAbs := by
    unfold numBits
    rw [hidx, hrows]
    rw [show ([false, decide (q.num < 0)] :: ((sNat q.num.natAbs).map pair ++
        [true, false] :: (sNat q.den).map pair)).take ((sNat q.num.natAbs).length + 1) =
        [false, decide (q.num < 0)] :: (sNat q.num.natAbs).map pair by
      rw [List.take_succ_cons, List.take_left' (by simp)]]
    simp only [List.tail_cons, List.map_map]
    have : ((fun r : List Bool => r.getD 1 false) ∘ pair) = lo := funext pair_getD
    rw [this]
    have := natOf_bits q.num.natAbs
    unfold natOf at this
    rwa [lowBits_bits] at this
  have hden : ofBits (denBits (bits (sRat q))) = q.den := by
    unfold denBits
    rw [hidx, hrows]
    rw [show ([false, decide (q.num < 0)] :: ((sNat q.num.natAbs).map pair ++
        [true, false] :: (sNat q.den).map pair)).drop ((sNat q.num.natAbs).length + 1 + 1) =
        (sNat q.den).map pair by
      rw [List.drop_succ_cons, show (sNat q.num.natAbs).map pair ++ [true, false] :: (sNat q.den).map pair =
        ((sNat q.num.natAbs).map pair ++ [[true, false]]) ++ (sNat q.den).map pair by simp,
        List.drop_left' (by simp)]]
    simp only [List.map_map]
    have : ((fun r : List Bool => r.getD 1 false) ∘ pair) = lo := funext pair_getD
    rw [this]
    have := natOf_bits q.den
    unfold natOf at this
    rwa [lowBits_bits] at this
  have hsgn : sgnOf (bits (sRat q)) = decide (q.num < 0) := by
    unfold sgnOf
    rw [hrows]
    rfl
  unfold ratOf
  rw [hnum, hden, hsgn]
  have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  by_cases hneg : q.num < 0
  · simp only [hneg, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_neg hneg]; push_cast; ring
    rw [this, neg_neg, hq]
  · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg (by omega)]
    rw [this, hq]

open IntConeFPT

open Turing Turing.MultiTapeTM

lemma bits_sInt (z : ℤ) : bits (sInt z) = [false, decide (z < 0)] ++ natTok z.natAbs := by
  simp only [sInt, OnlineCRS.Combine.encInt, bits_cons, pair_bit]
  rw [show bits (OnlineCRS.Combine.encNat z.natAbs) = natTok z.natAbs from bits_sNat _]

lemma bits_sInt_inj {z z' : ℤ} (h : bits (sInt z) = bits (sInt z')) : z = z' := by
  rw [bits_sInt, bits_sInt] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, decide_eq_decide] at h
  obtain ⟨hs, hn⟩ := h
  have hn' : z.natAbs = z'.natAbs := by
    have h1 := natOf_bits z.natAbs
    have h2 := natOf_bits z'.natAbs
    rw [bits_sNat] at h1 h2
    rw [← h1, ← h2, hn]
  omega

open Turing Turing.MultiTapeTM

lemma three_not_mem_sNat (n : ℕ) : (3 : Sym) ∉ sNat n := by
  simp only [sNat, OnlineCRS.Combine.encNat, List.mem_map, not_exists, not_and]
  intro b _
  cases b <;> decide

lemma three_not_mem_sInt (z : ℤ) : (3 : Sym) ∉ sInt z := by
  simp only [sInt, OnlineCRS.Combine.encInt, List.mem_cons]
  rintro (h | hs)
  · revert h; cases decide (z < 0) <;> decide
  · exact three_not_mem_sNat _ hs

lemma three_not_mem_sRat (q : ℚ) : (3 : Sym) ∉ sRat q := by
  simp only [sRat, OnlineCRS.Combine.encRat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro ((h | h) | h)
  · exact three_not_mem_sInt _ h
  · exact absurd h (by decide)
  · exact three_not_mem_sNat _ h

def join (ts : List (List Sym)) : List Sym := ts.flatMap fun t => t ++ [3]

lemma join_append (a b : List (List Sym)) : join (a ++ b) = join a ++ join b := by
  simp [join, List.flatMap_append]

def vecToks {n : ℕ} (x : Fin n → ℚ) : List (List Sym) := List.ofFn fun j => sRat (x j)
def intToks {n : ℕ} (x : Fin n → ℤ) : List (List Sym) := List.ofFn fun i => sInt (x i)
lemma encVec_join {n : ℕ} (x : Fin n → ℚ) : OnlineCRS.Combine.encVec x = join (vecToks x) := by
  simp [OnlineCRS.Combine.encVec, join, vecToks, List.ofFn_eq_map, List.flatMap_map]

lemma encIntVec_join {n : ℕ} (x : Fin n → ℤ) : IntConeFPT.encIntVec x = join (intToks x) := by
  simp [IntConeFPT.encIntVec, join, intToks, List.ofFn_eq_map, List.flatMap_map]

lemma chunks {α : Type} (w : ℕ) (l : List (List α)) (hl : ∀ c ∈ l, c.length = w) :
    (List.range l.length).map (fun i => (l.flatten.drop (i * w)).take w) = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc : c.length = w := hl c (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    congr 1
    · simp [← hc]
    · conv_rhs => rw [← ih (fun c' h => hl c' (by simp [h]))]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      rw [show (i + 1) * w = c.length + i * w by rw [hc]; ring, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]

end MergeW

end Toolkit

section R6All

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace PE
open MergeW

abbrev Tok := List Bool

def rows4 (x : List Bool) : List (List Bool) := Cslib.BitString.listRows (x.length / 4) 4 x
def marks (x : List Bool) : List (List Bool) := (rows4 x).map fun r => [r.getD 1 false]
def fidx (x : List Bool) : ℕ := @List.idxOf _ instBEqOfDecidableEq [true] (marks x)
def ctxBits (x : List Bool) : List Bool := ((rows4 x).take (fidx x)).flatMap fun r => r.drop 2
def payBits (x : List Bool) : List Bool := x.drop (4 * fidx x + 4)
def cts (x : List Bool) : Toks := tokens (ctxBits x)
def pts (x : List Bool) : Toks := tokens (payBits x)
def cap (x : List Bool) : ℕ := x.length
def dOf (x : List Bool) : ℕ := min (cap x) (natOf ((cts x).getD 0 []))
def kOf (x : List Bool) : ℕ := min (cap x) (natOf ((cts x).getD 1 []))
def tOf (x : List Bool) : ℕ := min (cap x) (natOf ((cts x).getD ((cts x).length - dOf x - 1) []))
def emptyIdx (l : Toks) : ℕ := @List.idxOf _ instBEqOfDecidableEq [] l

@[fun_prop]
theorem rows4_pt : ComputableInPolyTime rows4 encBits (encList encBits) := by
  unfold rows4
  fun_prop

@[fun_prop]
theorem marks_pt : ComputableInPolyTime marks encBits (encList encBits) := by
  unfold marks
  exact (ComputableTidilyInPolyTime.mapWithInput (f := fun (_ : List Bool) r => [r.getD 1 false])
    rows4_pt.tidy (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => [p.2.getD 1 false])
      (encPair encBits encBits) encBits).tidy).computableInPolyTime

@[fun_prop]
theorem fidx_pt : ComputableInPolyTime fidx encBits encUnary := by
  unfold fidx
  exact (ComputableTidilyInPolyTime.idxOfWithInput marks_pt.tidy (ComputableInPolyTime.const _).tidy).computableInPolyTime

@[fun_prop]
theorem ctxBits_pt : ComputableInPolyTime ctxBits encBits encBits := by
  unfold ctxBits
  have htake := ComputableTidilyInPolyTime.listTakeWithInput rows4_pt.tidy fidx_pt.tidy
  exact (ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun (_ : List Bool) r => r.drop 2) htake
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop 2)
      (encPair encBits encBits) encBits).tidy).computableInPolyTime

@[fun_prop]
theorem payBits_pt : ComputableInPolyTime payBits encBits encBits := by
  unfold payBits
  exact (ComputableTidilyInPolyTime.bitsDropWithInput (ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => 4 * fidx x + 4) encBits encUnary).tidy).computableInPolyTime

@[fun_prop]
theorem cts_pt : ComputableInPolyTime cts encBits (encList encBits) := tokens_pt.comp ctxBits_pt

@[fun_prop]
theorem pts_pt : ComputableInPolyTime pts encBits (encList encBits) := tokens_pt.comp payBits_pt

@[fun_prop]
theorem cap_pt : ComputableInPolyTime cap encBits encUnary := by
  unfold cap
  fun_prop

theorem getD_pt {γ : Type} {enc : γ ↪ List Bool} {l : γ → Toks} {i : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encBits)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => (l a).getD (i a) []) enc encBits :=
  ComputableInPolyTime.listGetDWithInput hl hi []

theorem capNat_pt {γ : Type} {enc : γ ↪ List Bool} {c : γ → ℕ} {t : γ → List Bool}
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a => min (c a) (natOf (t a))) enc encUnary :=
  ComputableInPolyTime.binary_min_unary' hc (natOf_pt.comp ht)

@[fun_prop]
theorem dOf_pt : ComputableInPolyTime dOf encBits encUnary :=
  capNat_pt cap_pt (getD_pt cts_pt (ComputableInPolyTime.const 0))

@[fun_prop]
theorem kOf_pt : ComputableInPolyTime kOf encBits encUnary :=
  capNat_pt cap_pt (getD_pt cts_pt (ComputableInPolyTime.const 1))

@[fun_prop]
theorem tOf_pt : ComputableInPolyTime tOf encBits encUnary :=
  capNat_pt cap_pt (getD_pt cts_pt
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => (cts x).length - dOf x - 1) encBits encUnary))

def mAt (p : List Bool × ℕ) : ℕ := min (cap p.1) (natOf ((cts p.1).getD p.2 []))
def degIdx (p : List Bool × ℕ) : ℕ :=
  p.2 + 1 + mAt p * (dOf p.1 + 1) + mAt p * (kOf p.1 + 1) + mAt p + 1
def coeffRegion (p : List Bool × ℕ) : Toks := (cts p.1).drop (degIdx p + 1)
def posStep (p : List Bool × ℕ) : ℕ := min (cap p.1) (degIdx p + 1 + emptyIdx (coeffRegion p) + 1)
def posOf (x : List Bool) : ℕ := (fun s => posStep (x, s))^[tOf x] 3

abbrev encXP : List Bool × ℕ ↪ List Bool := encPair encBits encUnary

theorem fstX_pt {β : Type} {encB : β ↪ List Bool} {f : List Bool → β}
    (hf : ComputableInPolyTime f encBits encB) :
    ComputableInPolyTime (fun p : List Bool × ℕ => f p.1) encXP encB :=
  hf.comp (g := fun p : List Bool × ℕ => p.1) (by fun_prop)

theorem snd_pt : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXP encUnary := by fun_prop

@[fun_prop]
theorem mAt_pt : ComputableInPolyTime mAt encXP encUnary :=
  capNat_pt (fstX_pt cap_pt) (getD_pt (fstX_pt cts_pt) snd_pt)

@[fun_prop]
theorem degIdx_pt : ComputableInPolyTime degIdx encXP encUnary := by
  unfold degIdx
  have h1 := mAt_pt
  have h2 := fstX_pt dOf_pt
  have h3 := fstX_pt kOf_pt
  have h4 := snd_pt
  fun_prop

@[fun_prop]
theorem coeffRegion_pt : ComputableInPolyTime coeffRegion encXP (encList encBits) := by
  unfold coeffRegion
  exact (ComputableTidilyInPolyTime.listDropWithInput (fstX_pt cts_pt).tidy
    (by have := degIdx_pt; fun_prop : ComputableInPolyTime (fun p : List Bool × ℕ => degIdx p + 1)
      encXP encUnary).tidy).computableInPolyTime

theorem emptyIdx_pt {γ : Type} {enc : γ ↪ List Bool} {l : γ → Toks}
    (hl : ComputableInPolyTime l enc (encList encBits)) :
    ComputableInPolyTime (fun a => emptyIdx (l a)) enc encUnary := by
  unfold emptyIdx
  exact (ComputableTidilyInPolyTime.idxOfWithInput hl.tidy (ComputableInPolyTime.const _).tidy).computableInPolyTime

@[fun_prop]
theorem posStep_pt : ComputableInPolyTime posStep encXP encUnary := by
  unfold posStep
  have h1 := degIdx_pt
  have h2 := emptyIdx_pt coeffRegion_pt
  have h3 := fstX_pt cap_pt
  fun_prop

lemma posIter_le (x : List Bool) (i : ℕ) : (fun s => posStep (x, s))^[i] 3 ≤ cap x + 3 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)

@[fun_prop]
theorem posOf_pt : ComputableInPolyTime posOf encBits encUnary := by
  unfold posOf
  refine (ComputableTidilyInPolyTime.iterateWith (par := fun x : List Bool => x)
    (step := fun x s => posStep (x, s)) (bound := fun x => x.length + 3)
    (ComputableInPolyTime.id').tidy tOf_pt.tidy (ComputableInPolyTime.const 3).tidy posStep_pt.tidy
    (PolyBounded.of_forall_le 3 1 (fun x => by simp; omega)) ?_).computableInPolyTime
  intro x i _
  simpa [cap] using posIter_le x i

def DOf (x : List Bool) : ℕ := min (cap x) (natOf ((cts x).getD (degIdx (x, posOf x)) []))
def coeffs (x : List Bool) : List ℚ :=
  ((coeffRegion (x, posOf x)).take (emptyIdx (coeffRegion (x, posOf x)))).map ratOf
def intQ (t : Tok) : ℚ :=
  if sgnOf t then -((natOf (t.drop 2) : ℕ) : ℚ) else ((natOf (t.drop 2) : ℕ) : ℚ)
def xsOf (x : List Bool) : List ℚ := ((pts x).take (dOf x)).map intQ
def rsOf (x : List Bool) : List ℚ :=
  (((cts x).drop ((cts x).length - dOf x)).take (dOf x)).map fun t => ((natOf t : ℕ) : ℚ)

theorem pairXP_pt : ComputableInPolyTime (fun x : List Bool => (x, posOf x)) encBits encXP :=
  ComputableInPolyTime.prod ComputableInPolyTime.id' posOf_pt

@[fun_prop]
theorem DOf_pt : ComputableInPolyTime DOf encBits encUnary :=
  capNat_pt cap_pt (getD_pt cts_pt (degIdx_pt.comp pairXP_pt))

@[fun_prop]
theorem coeffs_pt : ComputableInPolyTime coeffs encBits (encList encRat) := by
  unfold coeffs
  have hr : ComputableInPolyTime (fun x : List Bool => coeffRegion (x, posOf x)) encBits (encList encBits) :=
    coeffRegion_pt.comp pairXP_pt
  have ht := ComputableTidilyInPolyTime.listTakeWithInput hr.tidy (emptyIdx_pt hr).tidy
  exact ((ComputableTidilyInPolyTime.map ratOf_pt.tidy).comp ht).computableInPolyTime

@[fun_prop]
theorem intQ_pt : ComputableInPolyTime intQ encBits encRat := by
  unfold intQ
  have h : ComputableInPolyTime (fun t : List Bool => natOf (t.drop 2)) encBits encNat :=
    natOf_pt.comp (by fun_prop)
  fun_prop

@[fun_prop]
theorem xsOf_pt : ComputableInPolyTime xsOf encBits (encList encRat) := by
  unfold xsOf
  have ht := ComputableTidilyInPolyTime.listTakeWithInput pts_pt.tidy dOf_pt.tidy
  exact ((ComputableTidilyInPolyTime.map intQ_pt.tidy).comp ht).computableInPolyTime

@[fun_prop]
theorem rsOf_pt : ComputableInPolyTime rsOf encBits (encList encRat) := by
  unfold rsOf
  have hd := ComputableTidilyInPolyTime.listDropWithInput cts_pt.tidy
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => (cts x).length - dOf x) encBits encUnary).tidy
  have ht := ComputableTidilyInPolyTime.listTakeWithInput hd dOf_pt.tidy
  have hf : ComputableInPolyTime (fun t : List Bool => ((natOf t : ℕ) : ℚ)) encBits encRat := by fun_prop
  exact ((ComputableTidilyInPolyTime.map hf.tidy).comp ht).computableInPolyTime

def powProd (p : List ℚ × List ℕ) : ℚ := ((p.1.zip p.2).map fun q => (List.replicate q.2 q.1).prod).prod

@[fun_prop]
theorem powProd_pt : ComputableInPolyTime powProd (encPair (encList encRat) (encList encUnary)) encRat := by
  unfold powProd
  have hz : ComputableInPolyTime (fun p : List ℚ × List ℕ => p.1.zip p.2)
      (encPair (encList encRat) (encList encUnary)) (encList (encPair encRat encUnary)) :=
    ComputableInPolyTime.zip encRat encUnary
  have hf : ComputableInPolyTime (fun q : ℚ × ℕ => (List.replicate q.2 q.1).prod)
      (encPair encRat encUnary) encRat :=
    ComputableInPolyTime.rat_prod' (ComputableInPolyTime.replicate (by fun_prop) (by fun_prop))
  exact ComputableInPolyTime.rat_prod' ((ComputableTidilyInPolyTime.map hf.tidy).comp hz.tidy).computableInPolyTime

def sqOf (x : List Bool) : ℚ :=
  (((xsOf x).zip (rsOf x)).map fun xr => ((xr.1 - xr.2) / 2 ^ dOf x) ^ 2).sum

@[fun_prop]
theorem sqOf_pt : ComputableInPolyTime sqOf encBits encRat := by
  unfold sqOf
  have hz : ComputableInPolyTime (fun x : List Bool => (xsOf x).zip (rsOf x)) encBits
      (encList (encPair encRat encRat)) :=
    (ComputableInPolyTime.zip encRat encRat).comp (ComputableInPolyTime.prod xsOf_pt rsOf_pt)
  have hf : ComputableInPolyTime (fun q : List Bool × (ℚ × ℚ) => ((q.2.1 - q.2.2) / 2 ^ dOf q.1) ^ 2)
      (encPair encBits (encPair encRat encRat)) encRat := by
    have hd : ComputableInPolyTime (fun q : List Bool × (ℚ × ℚ) => dOf q.1)
        (encPair encBits (encPair encRat encRat)) encUnary :=
      dOf_pt.comp (g := fun q : List Bool × (ℚ × ℚ) => q.1) (by fun_prop)
    have h2 := ComputableInPolyTime.rat_two_pow' hd
    have ha : ComputableInPolyTime (fun q : List Bool × (ℚ × ℚ) => q.2.1)
        (encPair encBits (encPair encRat encRat)) encRat := by fun_prop
    have hb : ComputableInPolyTime (fun q : List Bool × (ℚ × ℚ) => q.2.2)
        (encPair encBits (encPair encRat encRat)) encRat := by fun_prop
    exact ComputableInPolyTime.rat_sq' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' ha hb) h2)
  exact ComputableInPolyTime.rat_sum'
    (ComputableTidilyInPolyTime.mapWithInput (f := fun (x : List Bool) (xr : ℚ × ℚ) =>
      ((xr.1 - xr.2) / 2 ^ dOf x) ^ 2) hz.tidy hf.tidy).computableInPolyTime

abbrev MSt := List (List ℕ × ℕ)
abbrev encMSt : MSt ↪ List Bool := encList (encPair (encList encUnary) encUnary)

def monStep (p : ℕ × MSt) : MSt :=
  (p.2.flatMap fun it => (List.range (it.2 + 1)).map fun e => (it.1 ++ [e], it.2 - e)).take p.1

def monsOf (x : List Bool) : List (List ℕ) :=
  ((fun S => monStep (cap x, S))^[dOf x] [([], DOf x)]).map Prod.fst

@[fun_prop]
theorem monStep_pt : ComputableInPolyTime monStep (encPair encUnary encMSt) encMSt := by
  unfold monStep
  have hinner : ComputableInPolyTime (fun it : List ℕ × ℕ =>
      (List.range (it.2 + 1)).map fun e => (it.1 ++ [e], it.2 - e))
      (encPair (encList encUnary) encUnary) encMSt := by
    have hr : ComputableInPolyTime (fun it : List ℕ × ℕ => List.range (it.2 + 1))
        (encPair (encList encUnary) encUnary) (encList encUnary) :=
      ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun it : List ℕ × ℕ => it.2 + 1)
        (by fun_prop)
    have hf : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1 ++ [q.2], q.1.2 - q.2))
        (encPair (encPair (encList encUnary) encUnary) encUnary) (encPair (encList encUnary) encUnary) := by
      have h1 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1 ++ [q.2])
          (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by
        have ha : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1)
            (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) :=
          (by fun_prop : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1)
            (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary)).tidy
        have hb : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => [q.2])
            (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) :=
          ComputableTidilyInPolyTime.cons'
            (by fun_prop : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2)
              (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary).tidy
            (ComputableInPolyTime.const []).tidy
        exact (ComputableTidilyInPolyTime.listAppend' ha hb).computableInPolyTime
      have h2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2 - q.2)
          (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.prod h1 h2
    exact (ComputableTidilyInPolyTime.mapWithInput
      (f := fun (it : List ℕ × ℕ) e => (it.1 ++ [e], it.2 - e)) hr.tidy hf.tidy).computableInPolyTime
  have hfm : ComputableTidilyInPolyTime (fun p : ℕ × MSt =>
      p.2.flatMap fun it => (List.range (it.2 + 1)).map fun e => (it.1 ++ [e], it.2 - e))
      (encPair encUnary encMSt) encMSt :=
    ComputableTidilyInPolyTime.flatMapWithInput
      (f := fun (_ : ℕ × MSt) (it : List ℕ × ℕ) => (List.range (it.2 + 1)).map fun e => (it.1 ++ [e], it.2 - e))
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × MSt => p.2) (encPair encUnary encMSt) encMSt).tidy
      (hinner.comp (g := fun q : (ℕ × MSt) × (List ℕ × ℕ) => q.2) (by fun_prop)).tidy
  exact (ComputableTidilyInPolyTime.listTakeWithInput hfm
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × MSt => p.1) (encPair encUnary encMSt) encUnary).tidy).computableInPolyTime

def MInv (D : ℕ) (c : ℕ) (i : ℕ) (S : MSt) : Prop :=
  S.length ≤ c + 1 ∧ ∀ it ∈ S, it.1.length ≤ i ∧ (∀ e ∈ it.1, e ≤ D) ∧ it.2 ≤ D

lemma MInv_step (D c i : ℕ) (S : MSt) (h : MInv D c i S) : MInv D c (i + 1) (monStep (c, S)) := by
  refine ⟨?_, ?_⟩
  · unfold monStep
    rw [List.length_take]
    exact le_trans (min_le_left _ _) (Nat.le_succ _)
  · intro it hit
    unfold monStep at hit
    have hit' := List.mem_of_mem_take hit
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hit'
    obtain ⟨it0, h0, e, he, rfl⟩ := hit'
    obtain ⟨hl, hE, hr⟩ := h.2 it0 h0
    refine ⟨by simp; omega, ?_, by simp; omega⟩
    intro e' he'
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact hE e' he'
    · omega

lemma sum_map_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

lemma MInv_size (D c i : ℕ) (S : MSt) (h : MInv D c i S) :
    (encMSt S).length ≤ (c + 1) * (2 * (2 * (i * (2 * D + 1)) + 1 + D) + 1) := by
  rw [length_encList]
  refine le_trans (sum_map_le S _ (2 * (2 * (i * (2 * D + 1)) + 1 + D) + 1) ?_)
    (Nat.mul_le_mul_right _ h.1)
  intro it hit
  obtain ⟨hl, hE, hr⟩ := h.2 it hit
  have h1 : (encList encUnary it.1).length ≤ i * (2 * D + 1) := by
    rw [length_encList]
    refine le_trans (sum_map_le it.1 _ (2 * D + 1) ?_) (Nat.mul_le_mul_right _ hl)
    intro e he
    have := hE e he
    simp only [encUnary_apply, List.length_replicate]
    omega
  rw [length_encPair]
  simp only [encUnary_apply, List.length_replicate]
  omega

theorem monIter_pt : ComputableInPolyTime
    (fun x : List Bool => (fun S => monStep (cap x, S))^[dOf x] [([], DOf x)]) encBits encMSt := by
  have hinit : ComputableInPolyTime (fun x : List Bool => ([([], DOf x)] : MSt)) encBits encMSt := by
    have h1 : ComputableInPolyTime (fun x : List Bool => (([] : List ℕ), DOf x)) encBits
        (encPair (encList encUnary) encUnary) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const []) DOf_pt
    exact (ComputableTidilyInPolyTime.cons' h1.tidy (ComputableInPolyTime.const []).tidy).computableInPolyTime
  refine ((ComputableTidilyInPolyTime.iterateWith_spec (par := cap) (count := dOf)
    (init := fun x : List Bool => ([([], DOf x)] : MSt)) (step := fun c S => monStep (c, S))
    cap_pt.tidy dOf_pt.tidy hinit.tidy monStep_pt.tidy
    (fun x i S => MInv (DOf x) (cap x) i S) ?_ ?_
    (size := fun x => (x.length + 1) * (2 * (2 * (x.length * (2 * x.length + 1)) + 1 + x.length) + 1))
    ?_ ?_).1).computableInPolyTime
  · intro x
    refine ⟨by simp, ?_⟩
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    simp
  · intro x i S _ h
    exact MInv_step _ _ _ _ h
  · refine PolyBounded.of_forall_le 9 3 (fun x => ?_)
    simp only [encBits_apply]
    have h : 2 * (2 * (x.length * (2 * x.length + 1)) + 1 + x.length) + 1 ≤ 9 * (x.length + 1) ^ 2 := by
      nlinarith [Nat.zero_le x.length]
    calc (x.length + 1) * (2 * (2 * (x.length * (2 * x.length + 1)) + 1 + x.length) + 1)
        ≤ (x.length + 1) * (9 * (x.length + 1) ^ 2) := Nat.mul_le_mul_left _ h
      _ = 9 * (x.length + 1) ^ 3 := by ring
  · intro x i S hi h
    refine le_trans (MInv_size _ _ _ _ h) ?_
    have hD : DOf x ≤ x.length := min_le_left _ _
    have hd : dOf x ≤ x.length := min_le_left _ _
    have hi' : i ≤ x.length := le_trans hi hd
    simp only [cap]
    gcongr

@[fun_prop]
theorem monsOf_pt : ComputableInPolyTime monsOf encBits (encList (encList encUnary)) := by
  unfold monsOf
  exact ((ComputableTidilyInPolyTime.map (f := Prod.fst)
    (by fun_prop : ComputableInPolyTime (Prod.fst : List ℕ × ℕ → List ℕ)
      (encPair (encList encUnary) encUnary) (encList encUnary)).tidy).comp monIter_pt.tidy).computableInPolyTime

def cqOf (x : List Bool) : ℚ :=
  (((coeffs x).zip (monsOf x)).map fun ce => ce.1 * powProd (xsOf x, ce.2)).sum

@[fun_prop]
theorem cqOf_pt : ComputableInPolyTime cqOf encBits encRat := by
  unfold cqOf
  have hz : ComputableInPolyTime (fun x : List Bool => (coeffs x).zip (monsOf x)) encBits
      (encList (encPair encRat (encList encUnary))) :=
    (ComputableInPolyTime.zip encRat (encList encUnary)).comp (ComputableInPolyTime.prod coeffs_pt monsOf_pt)
  have hf : ComputableInPolyTime (fun q : List Bool × (ℚ × List ℕ) => q.2.1 * powProd (xsOf q.1, q.2.2))
      (encPair encBits (encPair encRat (encList encUnary))) encRat := by
    have hx : ComputableInPolyTime (fun q : List Bool × (ℚ × List ℕ) => xsOf q.1)
        (encPair encBits (encPair encRat (encList encUnary))) (encList encRat) :=
      xsOf_pt.comp (g := fun q : List Bool × (ℚ × List ℕ) => q.1) (by fun_prop)
    have he : ComputableInPolyTime (fun q : List Bool × (ℚ × List ℕ) => q.2.2)
        (encPair encBits (encPair encRat (encList encUnary))) (encList encUnary) := by fun_prop
    have hc : ComputableInPolyTime (fun q : List Bool × (ℚ × List ℕ) => q.2.1)
        (encPair encBits (encPair encRat (encList encUnary))) encRat := by fun_prop
    exact ComputableInPolyTime.rat_mul' hc (powProd_pt.comp (ComputableInPolyTime.prod hx he))
  exact ComputableInPolyTime.rat_sum'
    (ComputableTidilyInPolyTime.mapWithInput (f := fun (x : List Bool) (ce : ℚ × List ℕ) =>
      ce.1 * powProd (xsOf x, ce.2)) hz.tidy hf.tidy).computableInPolyTime

def evalF (x : List Bool) : List Bool :=
  serialize ((pts x).take (dOf x + kOf x)) ++ ratTok (cqOf x) ++ ratTok (sqOf x) ++ [true, true]

theorem evalF_pt : ComputableInPolyTime evalF encBits encBits := by
  unfold evalF
  have h1 : ComputableInPolyTime (fun x : List Bool => serialize ((pts x).take (dOf x + kOf x))) encBits encBits :=
    serialize_pt.comp (ComputableTidilyInPolyTime.listTakeWithInput pts_pt.tidy
      (by fun_prop : ComputableInPolyTime (fun x : List Bool => dOf x + kOf x) encBits encUnary).tidy).computableInPolyTime
  have h2 : ComputableInPolyTime (fun x : List Bool => ratTok (cqOf x)) encBits encBits := ratTok_pt.comp cqOf_pt
  have h3 : ComputableInPolyTime (fun x : List Bool => ratTok (sqOf x)) encBits encBits := ratTok_pt.comp sqOf_pt
  exact (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend h1.tidy h2.tidy) h3.tidy)
    (ComputableInPolyTime.const _).tidy).computableInPolyTime

end PE

open Turing Turing.MultiTapeTM

namespace PE
open MergeW

section GenIdx
variable {β : Type} [DecidableEq β]

lemma idxOf_first (a : β) (l r : List β) (h : a ∉ l) : (l ++ a :: r).idxOf a = l.length := by
  rw [List.idxOf_append_of_notMem h]
  simp

end GenIdx

lemma emptyIdx_first (l r : Toks) (h : ([] : List Bool) ∉ l) : emptyIdx (l ++ [] :: r) = l.length :=
  idxOf_first [] l r h

def quad (s : Sym) : List Bool := [false, false] ++ pair s

lemma rows4_append (ctx : List Sym) (m : ℕ) (rest : List Bool) :
    Cslib.BitString.listRows (ctx.length + m) 4 ((ctx.map quad).flatten ++ rest) =
      ctx.map quad ++ Cslib.BitString.listRows m 4 rest := by
  induction ctx with
  | nil => simp
  | cons s ctx ih =>
    rw [List.length_cons, show ctx.length + 1 + m = (ctx.length + m) + 1 by omega, List.map_cons,
      List.flatten_cons, List.append_assoc,
      Cslib.BitString.listRows_succ_append _ _ (by simp [quad, pair]), ih]
    rfl

lemma bits_frame (ctx pay : List Sym) :
    bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 1 :: pay) =
      (ctx.map quad).flatten ++ ([false, true, false, true] ++ bits pay) := by
  have h1 : bits (ctx.flatMap fun s => [(0 : Sym), s]) = (ctx.map quad).flatten := by
    induction ctx with
    | nil => rfl
    | cons s ctx ih =>
      simp only [List.flatMap_cons, bits_append, ih, List.map_cons, List.flatten_cons]
      rfl
  rw [bits_append, h1]
  rfl

lemma quad_flatten_length (ctx : List Sym) : (ctx.map quad).flatten.length = 4 * ctx.length := by
  induction ctx with
  | nil => rfl
  | cons s ctx ih => simp [quad, pair, ih]; omega

theorem unframe (ctx pay : List Sym) :
    ctxBits (bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 1 :: pay)) = bits ctx ∧
    payBits (bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 1 :: pay)) = bits pay := by
  set x := bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 1 :: pay) with hx
  have hxe : x = (ctx.map quad).flatten ++ ([false, true, false, true] ++ bits pay) := bits_frame ctx pay
  have hlen : x.length = 4 * ctx.length + 4 + 2 * pay.length := by
    rw [hxe, List.length_append, quad_flatten_length, List.length_append, bits_length]
    simp only [List.length_cons, List.length_nil]; omega
  have hrows : ∃ R, rows4 x = ctx.map quad ++ [false, true, false, true] :: R := by
    unfold rows4
    rw [hlen, show (4 * ctx.length + 4 + 2 * pay.length) / 4 = ctx.length + (pay.length / 2 + 1) by omega,
      hxe, rows4_append, Cslib.BitString.listRows_succ_append _ _ (by simp)]
    exact ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := hrows
  have hfidx : fidx x = ctx.length := by
    unfold fidx marks
    rw [hR, List.map_append, List.map_cons]
    have := idxOf_first ([true] : List Bool) ((ctx.map quad).map fun r => [r.getD 1 false])
      (R.map fun r => [r.getD 1 false]) (by simp [quad])
    simpa using this
  constructor
  · unfold ctxBits
    rw [hfidx, hR, List.take_left' (by simp)]
    simp [bits, List.flatMap_map, quad]
  · unfold payBits
    rw [hfidx, hxe, ← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, quad_flatten_length]; rfl)

end PE

open Turing Turing.MultiTapeTM

namespace PE
open MergeW

/-! ### Monomials -/

def toL {d : ℕ} (m : Fin d → ℕ) : List ℕ := List.ofFn m

def expand (S : MSt) : MSt :=
  S.flatMap fun it => (List.range (it.2 + 1)).map fun e => (it.1 ++ [e], it.2 - e)

lemma expand_iter (d : ℕ) : ∀ S : MSt, (expand^[d] S).map Prod.fst =
    S.flatMap fun it => (IntConeFPT.monomials d it.2).map fun m => it.1 ++ toL m := by
  induction d with
  | zero =>
    intro S
    simp only [Function.iterate_zero, id_eq, IntConeFPT.monomials, toL, List.map_cons, List.map_nil,
      List.ofFn_zero, List.append_nil]
    induction S with
    | nil => rfl
    | cons a S ih => simp [ih]
  | succ d ih =>
    intro S
    rw [Function.iterate_succ_apply, ih (expand S)]
    unfold expand
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro it _
    simp only [IntConeFPT.monomials, List.flatMap_map, List.map_flatMap, List.map_map]
    apply List.flatMap_congr
    intro e _
    apply List.map_congr_left
    intro m _
    simp [toL, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc]

lemma monomials_length_pos (d D : ℕ) : 1 ≤ (IntConeFPT.monomials d D).length := by
  induction d generalizing D with
  | zero => simp [IntConeFPT.monomials]
  | succ d ih =>
    simp only [IntConeFPT.monomials, List.length_flatMap, List.length_map]
    have h0 : (IntConeFPT.monomials d (D - 0)).length ≤
        ((List.range (D + 1)).map fun e => (IntConeFPT.monomials d (D - e)).length).sum :=
      List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)
    exact le_trans (ih _) h0

lemma monomials_length_mono (d D : ℕ) :
    (IntConeFPT.monomials d D).length ≤ (IntConeFPT.monomials (d + 1) D).length := by
  simp only [IntConeFPT.monomials, List.length_flatMap, List.length_map]
  exact List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)

lemma monomials_length_le {j d : ℕ} (h : j ≤ d) (D : ℕ) :
    (IntConeFPT.monomials j D).length ≤ (IntConeFPT.monomials d D).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (monomials_length_mono _ D)

lemma succ_le_monomials_length (d D : ℕ) : D + 1 ≤ (IntConeFPT.monomials (d + 1) D).length := by
  simp only [IntConeFPT.monomials, List.length_flatMap, List.length_map]
  have : ∀ e ∈ List.range (D + 1), 1 ≤ (IntConeFPT.monomials d (D - e)).length :=
    fun e _ => monomials_length_pos _ _
  calc D + 1 = ((List.range (D + 1)).map fun _ => 1).sum := by simp
    _ ≤ ((List.range (D + 1)).map fun e => (IntConeFPT.monomials d (D - e)).length).sum :=
      List.sum_le_sum this

lemma expand_iter_length (j D : ℕ) :
    (expand^[j] [([], D)]).length = (IntConeFPT.monomials j D).length := by
  have := congrArg List.length (expand_iter j [([], D)])
  simpa using this

lemma monStep_iter (c D : ℕ) (d : ℕ) (hc : (IntConeFPT.monomials d D).length ≤ c) :
    ∀ j ≤ d, (fun S => monStep (c, S))^[j] [([], D)] = expand^[j] [([], D)] := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    show (expand (expand^[j] [([], D)])).take c = _
    apply List.take_of_length_le
    rw [← Function.iterate_succ_apply' expand, expand_iter_length]
    exact le_trans (monomials_length_le hj D) hc

theorem mons_eq (c D d : ℕ) (hc : (IntConeFPT.monomials d D).length ≤ c) :
    ((fun S => monStep (c, S))^[d] [([], D)]).map Prod.fst = (IntConeFPT.monomials d D).map toL := by
  rw [monStep_iter c D d hc d le_rfl, expand_iter]
  simp

end PE

open Turing Turing.MultiTapeTM

namespace PE
open MergeW

/-- One block of a type: row count, `X` (matrices and right-hand side), degree token,
coefficient tokens, terminator. -/
theorem block_step (x : List Bool) (pre rest X cs : Toks) (m : ℕ) (Dt : Tok)
    (hts : cts x = pre ++ (bits (sNat m) :: (X ++ Dt :: (cs ++ [[]]))) ++ rest)
    (hX : X.length = m * (dOf x + 1) + m * (kOf x + 1) + m + 1)
    (hcs : ([] : List Bool) ∉ cs) (hcap : (cts x).length ≤ cap x) :
    degIdx (x, pre.length) = pre.length + 1 + X.length ∧
    (cts x).getD (pre.length + 1 + X.length) [] = Dt ∧
    coeffRegion (x, pre.length) = cs ++ [] :: rest ∧
    posStep (x, pre.length) = pre.length + (1 + X.length + 1 + cs.length + 1) := by
  have hlen : (cts x).length = pre.length + (1 + X.length + 1 + cs.length + 1) + rest.length := by
    rw [hts]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hm : mAt (x, pre.length) = m := by
    unfold mAt
    have : (cts x).getD pre.length [] = bits (sNat m) := by
      rw [hts, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right le_rfl]
      simp
    simp only [this, natOf_bits]
    exact min_eq_right (by nlinarith [hX, hlen, hcap])
  have hdeg : degIdx (x, pre.length) = pre.length + 1 + X.length := by
    simp only [degIdx, hm, hX]
    ring
  have hsplit : cts x = (pre ++ bits (sNat m) :: X) ++ Dt :: (cs ++ [] :: rest) := by
    rw [hts]; simp [List.append_assoc]
  have hget : (cts x).getD (pre.length + 1 + X.length) [] = Dt := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp
    rw [show pre.length + 1 + X.length - (pre.length + (X.length + 1)) = 0 by omega]
    rfl
  have hreg : coeffRegion (x, pre.length) = cs ++ [] :: rest := by
    unfold coeffRegion
    rw [hdeg]
    show (cts x).drop (pre.length + 1 + X.length + 1) = _
    rw [hsplit, show (pre ++ bits (sNat m) :: X) ++ Dt :: (cs ++ [] :: rest) =
      ((pre ++ bits (sNat m) :: X) ++ [Dt]) ++ (cs ++ [] :: rest) by simp]
    exact List.drop_left' (by simp; omega)
  refine ⟨hdeg, hget, hreg, ?_⟩
  unfold posStep
  rw [hdeg, hreg, emptyIdx_first cs rest hcs]
  rw [show pre.length + (1 + X.length + 1 + cs.length + 1) =
    pre.length + 1 + X.length + 1 + cs.length + 1 by omega]
  exact min_eq_right (by show _ ≤ cap x; omega)

def IsBlock (d k : ℕ) (B : Toks) : Prop :=
  ∃ (m : ℕ) (X cs : Toks) (Dt : Tok), B = bits (sNat m) :: (X ++ Dt :: (cs ++ [[]])) ∧
    X.length = m * (d + 1) + m * (k + 1) + m + 1 ∧ ([] : List Bool) ∉ cs

lemma IsBlock.step {x : List Bool} {B : Toks} (hB : IsBlock (dOf x) (kOf x) B) (pre rest : Toks)
    (hts : cts x = pre ++ B ++ rest) (hcap : (cts x).length ≤ cap x) :
    posStep (x, pre.length) = pre.length + B.length := by
  obtain ⟨m, X, cs, Dt, rfl, hX, hcs⟩ := hB
  rw [(block_step x pre rest X cs m Dt hts hX hcs hcap).2.2.2]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem pos_iter (x : List Bool) (pre rest : Toks) (Bs : List Toks)
    (hBs : ∀ B ∈ Bs, IsBlock (dOf x) (kOf x) B)
    (hts : cts x = pre ++ Bs.flatten ++ rest) (hcap : (cts x).length ≤ cap x) :
    ∀ s ≤ Bs.length, (fun p => posStep (x, p))^[s] pre.length = pre.length + (Bs.take s).flatten.length := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hlt : s < Bs.length := by omega
    have hsplit : Bs = Bs.take s ++ Bs[s] :: Bs.drop (s + 1) := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    have hts' : cts x = (pre ++ (Bs.take s).flatten) ++ Bs[s] ++ ((Bs.drop (s + 1)).flatten ++ rest) := by
      have hfl : Bs.flatten = (Bs.take s).flatten ++ (Bs[s] ++ (Bs.drop (s + 1)).flatten) := by
        refine (congrArg List.flatten hsplit).trans ?_
        rw [List.flatten_append, List.flatten_cons]
      rw [hts, hfl]
      simp [List.append_assoc]
    have := IsBlock.step (hBs _ (List.getElem_mem hlt)) (pre ++ (Bs.take s).flatten)
      ((Bs.drop (s + 1)).flatten ++ rest) hts' hcap
    rw [List.length_append] at this
    rw [this, List.take_succ_eq_append_getElem hlt, List.flatten_append, List.length_append,
      List.flatten_singleton]
    omega

end PE

open Turing Turing.MultiTapeTM

namespace PE
open MergeW IntConeFPT

/-! ### Token structure of the instance -/

@[simp] lemma join_nil' : join [] = [] := rfl
@[simp] lemma join_cons' (t : List Sym) (ts : List (List Sym)) : join (t :: ts) = t ++ [3] ++ join ts := by
  simp [join]
lemma join_flatMap {α : Type} (l : List α) (f : α → List (List Sym)) :
    join (l.flatMap f) = l.flatMap fun a => join (f a) := by
  simp [join, List.flatMap_assoc]

def No3 (ts : List (List Sym)) : Prop := ∀ t ∈ ts, (3 : Sym) ∉ t

lemma No3.append {a b : List (List Sym)} (ha : No3 a) (hb : No3 b) : No3 (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h
lemma No3.cons {t : List Sym} {a : List (List Sym)} (ht : (3 : Sym) ∉ t) (ha : No3 a) : No3 (t :: a) := by
  intro t' ht'
  rcases List.mem_cons.mp ht' with rfl | h
  · exact ht
  · exact ha _ h
lemma No3.nil : No3 [] := by intro t ht; simp at ht
lemma No3.flatMap {α : Type} {l : List α} {f : α → List (List Sym)} (h : ∀ a, No3 (f a)) :
    No3 (l.flatMap f) := by
  intro t ht
  obtain ⟨a, _, hta⟩ := List.mem_flatMap.mp ht
  exact h a t hta
lemma No3.vec {n : ℕ} (x : Fin n → ℚ) : No3 (vecToks x) := by
  intro t ht
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp ht
  exact three_not_mem_sRat _
lemma No3.int {n : ℕ} (x : Fin n → ℤ) : No3 (intToks x) := by
  intro t ht
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp ht
  exact three_not_mem_sInt _

def matToks {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) : List (List Sym) :=
  (List.finRange p).flatMap fun i => vecToks (A i) ++ [[]]

lemma encMat_join {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) :
    RobustToDynamics.encMat A = join (matToks A) := by
  unfold RobustToDynamics.encMat matToks
  rw [join_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [join_append, encVec_join]
  simp

lemma No3.mat {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) : No3 (matToks A) :=
  No3.flatMap fun i => (No3.vec _).append (No3.cons (by simp) No3.nil)

lemma matToks_length {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) : (matToks A).length = p * (q + 1) := by
  simp [matToks, vecToks, List.length_flatMap]

lemma vecToks_length {n : ℕ} (x : Fin n → ℚ) : (vecToks x).length = n := by simp [vecToks]

def blockX (I : Instance) (s : Fin I.τ) : List (List Sym) :=
  matToks (I.Aloc s) ++ matToks (I.Bloc s) ++ vecToks (I.bloc s) ++ [[]]

def blockToks (I : Instance) (s : Fin I.τ) : List (List Sym) :=
  sNat (I.m s) :: (blockX I s ++ sNat (I.deg s) :: (vecToks (I.coeff s) ++ [[]]))

def tailToks (I : Instance) : List (List Sym) :=
  [sNat I.mQ] ++ matToks I.QY ++ matToks I.QV ++ vecToks I.cQ ++ [[]] ++ [sNat I.mA] ++
    ((List.finRange I.τ).flatMap fun t => matToks (I.AY t) ++ matToks (I.AV t)) ++
    matToks I.AN ++ vecToks I.cA ++ [[]]

def instToks (I : Instance) : List (List Sym) :=
  [sNat I.d, sNat I.k, sNat I.τ] ++ ((List.finRange I.τ).flatMap (blockToks I) ++ tailToks I)

lemma encInstance_join (I : Instance) : encInstance I = join (instToks I) := by
  have hb : ∀ s : Fin I.τ, join (blockToks I s) =
      OnlineCRS.Combine.encNat (I.m s) ++ [3] ++ RobustToDynamics.encMat (I.Aloc s) ++
        RobustToDynamics.encMat (I.Bloc s) ++ OnlineCRS.Combine.encVec (I.bloc s) ++ [3] ++
        OnlineCRS.Combine.encNat (I.deg s) ++ [3] ++ OnlineCRS.Combine.encVec (I.coeff s) ++ [3] := by
    intro s
    simp [blockToks, blockX, join_append, encMat_join, encVec_join, List.append_assoc]
  have ht : ((List.finRange I.τ).flatMap fun t =>
      RobustToDynamics.encMat (I.AY t) ++ RobustToDynamics.encMat (I.AV t)) =
      join ((List.finRange I.τ).flatMap fun t => matToks (I.AY t) ++ matToks (I.AV t)) := by
    rw [join_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [join_append, encMat_join, encMat_join]
  unfold encInstance instToks tailToks
  rw [ht]
  simp only [join_append, join_flatMap, hb, join_cons', join_nil', encMat_join, encVec_join,
    List.append_assoc, List.nil_append, List.cons_append, List.append_nil]

lemma No3.block (I : Instance) (s : Fin I.τ) : No3 (blockToks I s) := by
  refine No3.cons (three_not_mem_sNat _) (No3.append ?_ (No3.cons (three_not_mem_sNat _)
    ((No3.vec _).append (No3.cons (by simp) No3.nil))))
  exact (((No3.mat _).append (No3.mat _)).append (No3.vec _)).append (No3.cons (by simp) No3.nil)

lemma No3.inst (I : Instance) : No3 (instToks I) := by
  unfold instToks tailToks
  repeat' first
    | exact No3.nil
    | exact No3.mat _
    | exact No3.vec _
    | exact No3.block I _
    | exact three_not_mem_sNat _
    | exact List.not_mem_nil
    | (apply No3.flatMap; intro _)
    | apply No3.cons
    | apply No3.append

def ctxToks (I : Instance) (t : Fin I.τ) (r : Residue I.d) : List (List Sym) :=
  instToks I ++ sNat t :: List.ofFn fun i => sNat (r i)

lemma encLocal_join (I : Instance) (t : Fin I.τ) (r : Residue I.d) :
    encLocal I t r = join (ctxToks I t r) := by
  unfold encLocal ctxToks encResidue
  rw [encInstance_join, join_append, join_cons']
  simp [join, List.ofFn_eq_map, List.flatMap_map, List.append_assoc]

lemma No3.ctx (I : Instance) (t : Fin I.τ) (r : Residue I.d) : No3 (ctxToks I t r) := by
  refine (No3.inst I).append (No3.cons (three_not_mem_sNat _) ?_)
  intro tk htk
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp htk
  exact three_not_mem_sNat _

lemma join_length_ge (ts : List (List Sym)) : ts.length ≤ (join ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [join_cons', List.length_append, List.length_cons, List.length_nil]; omega

end PE

open Turing Turing.MultiTapeTM

namespace PE
open MergeW IntConeFPT

lemma zip_ofFn_map {α β γ : Type} (l : List β) (c : Fin l.length → α) (g : β → γ) :
    List.zip (List.ofFn c) (l.map g) = List.ofFn fun j : Fin l.length => (c j, g (l.get j)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

lemma zip_ofFn_ofFn {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    List.zip (List.ofFn a) (List.ofFn b) = List.ofFn fun i => (a i, b i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

lemma powProd_ofFn {d : ℕ} (a : Fin d → ℚ) (e : Fin d → ℕ) :
    powProd (List.ofFn a, toL e) = ∏ i, a i ^ e i := by
  unfold powProd toL
  rw [zip_ofFn_ofFn, List.map_ofFn, List.prod_ofFn]
  simp [List.prod_replicate]

lemma intQ_bits (z : ℤ) : intQ (bits (sInt z)) = (z : ℚ) := by
  have hrows : rows (bits (sInt z)) = [false, decide (z < 0)] :: (sNat z.natAbs).map pair := by
    rw [rows_bits]
    simp [sInt, OnlineCRS.Combine.encInt, pair_bit]
  have hs : sgnOf (bits (sInt z)) = decide (z < 0) := by
    unfold sgnOf; rw [hrows]; rfl
  have hn : natOf ((bits (sInt z)).drop 2) = z.natAbs := by
    rw [bits_sInt]
    show natOf (natTok z.natAbs) = _
    rw [← bits_sNat, natOf_bits]
  unfold intQ
  rw [hs, hn]
  by_cases hneg : z < 0
  · simp only [hneg, decide_true, if_true]
    rw [Nat.cast_natAbs, abs_of_neg hneg]; push_cast; ring
  · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
    rw [Nat.cast_natAbs, abs_of_nonneg (by omega)]

lemma bits_sRat_ne_nil (q : ℚ) : bits (sRat q) ≠ [] := by
  rw [bits_sRat]; simp [ratTok]

lemma flatMap_frame_length (w : List Sym) : (w.flatMap fun s => [(0 : Sym), s]).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]; omega

section Spec

variable (I : Instance) (hI : I.Valid) (t : Fin I.τ) (r : Residue I.d) (x : Fin I.d → ℤ)
  (u : Fin I.k → ℚ)

def cqV : ℚ := ∑ j : Fin (monomials I.d (I.deg t)).length,
  I.coeff t j * ∏ i, (x i : ℚ) ^ ((monomials I.d (I.deg t)).get j i)

def sqV : ℚ := ∑ i, (((x i : ℚ) - ((r i : ℕ) : ℚ)) / 2 ^ I.d) ^ 2

def inpX : List Bool :=
  bits ((encLocal I t r).flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 1 :: encGen x u)

include hI in
theorem spec : evalF (inpX I t r x u) =
    bits (encGen x u ++ OnlineCRS.Combine.encRat (cqV I t x) ++ OnlineCRS.Combine.encRat (sqV I r x) ++ [3]) := by
  set X := inpX I t r x u with hXdef
  have hgen : encGen x u = join (intToks x ++ vecToks u) := by
    unfold encGen; rw [join_append, encIntVec_join, encVec_join]
  have hc : cts X = (ctxToks I t r).map bits := by
    unfold cts
    rw [hXdef, inpX, (unframe _ _).1, encLocal_join]
    exact tokens_bits _ (No3.ctx I t r)
  have hp : pts X = (intToks x ++ vecToks u).map bits := by
    unfold pts
    rw [hXdef, inpX, (unframe _ _).2, hgen]
    exact tokens_bits _ ((No3.int x).append (No3.vec u))
  have hXlen : X.length = 2 * (2 * (encLocal I t r).length + 2 + (encGen x u).length) := by
    rw [hXdef, inpX, bits_length, List.length_append, flatMap_frame_length]
    simp only [List.length_cons]; omega
  have hcl : (ctxToks I t r).length ≤ (encLocal I t r).length := by
    rw [encLocal_join]; exact join_length_ge _
  have hpl : (intToks x ++ vecToks u).length ≤ (encGen x u).length := by
    rw [hgen]; exact join_length_ge _
  have hctxlen : (ctxToks I t r).length = (instToks I).length + 1 + I.d := by
    simp [ctxToks]; omega
  have hcap : (cts X).length ≤ cap X := by
    rw [hc, List.length_map]; show _ ≤ X.length; omega
  have hd : dOf X = I.d := by
    unfold dOf
    rw [hc, show ((ctxToks I t r).map bits).getD 0 [] = bits (sNat I.d) from rfl, natOf_bits]
    exact min_eq_right (by show _ ≤ X.length; omega)
  have hk : kOf X = I.k := by
    unfold kOf
    rw [hc, show ((ctxToks I t r).map bits).getD 1 [] = bits (sNat I.k) from rfl, natOf_bits]
    have : I.k ≤ (intToks x ++ vecToks u).length := by simp [vecToks]
    exact min_eq_right (by show _ ≤ X.length; omega)
  -- blocks
  let pre : Toks := [bits (sNat I.d), bits (sNat I.k), bits (sNat I.τ)]
  let Bs : List Toks := (List.finRange I.τ).map fun s => (blockToks I s).map bits
  let rest : Toks := (tailToks I ++ sNat t :: List.ofFn fun i => sNat (r i)).map bits
  have hts : cts X = pre ++ Bs.flatten ++ rest := by
    rw [hc]
    simp only [ctxToks, instToks, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, pre, Bs,
      rest, List.flatMap_def, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.map_flatten, List.map_map]
    rfl
  have hBlen : Bs.length = I.τ := by simp [Bs]
  have hBs : ∀ B ∈ Bs, IsBlock (dOf X) (kOf X) B := by
    intro B hB
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
    refine ⟨I.m s, (blockX I s).map bits, (vecToks (I.coeff s)).map bits, bits (sNat (I.deg s)), ?_, ?_, ?_⟩
    · simp [blockToks]
    · rw [hd, hk]
      simp [blockX, matToks_length, vecToks_length]
      ring
    · intro h
      obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
      exact bits_sRat_ne_nil _ hq'
  have hBtok : ∀ B ∈ Bs, 1 ≤ B.length := by
    intro B hB
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
    simp [blockToks]
  have hτle : I.τ ≤ (cts X).length := by
    have h1 : Bs.length ≤ Bs.flatten.length := by
      rw [List.length_flatten]
      calc Bs.length = (Bs.map fun _ => 1).sum := by simp
        _ ≤ (Bs.map List.length).sum := List.sum_le_sum (fun B hB => hBtok B hB)
    rw [hts]; simp only [List.length_append]; omega
  have ht : tOf X = t := by
    unfold tOf
    have : (cts X).getD ((cts X).length - dOf X - 1) [] = bits (sNat t) := by
      rw [hd, hc, List.length_map, hctxlen, show (instToks I).length + 1 + I.d - I.d - 1 = (instToks I).length by omega,
        List.getD_eq_getElem?_getD]
      simp [ctxToks]
    rw [this, natOf_bits]
    exact min_eq_right (by have := t.2; omega)
  have hpos : posOf X = pre.length + (Bs.take t).flatten.length := by
    unfold posOf
    rw [ht]
    exact pos_iter X pre rest Bs hBs hts hcap t (by rw [hBlen]; exact t.2.le)
  -- the block of type `t`
  have htlt : (t : ℕ) < Bs.length := by rw [hBlen]; exact t.2
  have hBt : Bs[(t : ℕ)] = (blockToks I t).map bits := by simp [Bs]
  let pre' : Toks := pre ++ (Bs.take t).flatten
  let rest' : Toks := (Bs.drop (t + 1)).flatten ++ rest
  let Xb : Toks := (blockX I t).map bits
  let cs : Toks := (vecToks (I.coeff t)).map bits
  have hpre' : pre'.length = posOf X := by rw [hpos]; simp [pre']
  have hts' : cts X = pre' ++ (bits (sNat (I.m t)) :: (Xb ++ bits (sNat (I.deg t)) :: (cs ++ [[]]))) ++ rest' := by
    have hfl : Bs.flatten = (Bs.take t).flatten ++ (Bs[(t : ℕ)] ++ (Bs.drop (t + 1)).flatten) := by
      have hsplit : Bs = Bs.take t ++ Bs[(t : ℕ)] :: Bs.drop (t + 1) := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      refine (congrArg List.flatten hsplit).trans ?_
      rw [List.flatten_append, List.flatten_cons]
    rw [hts, hfl, hBt]
    simp [pre', rest', Xb, cs, blockToks, List.append_assoc]
  have hXb : Xb.length = I.m t * (dOf X + 1) + I.m t * (kOf X + 1) + I.m t + 1 := by
    rw [hd, hk]
    simp [Xb, blockX, matToks_length, vecToks_length]
    ring
  have hcs : ([] : List Bool) ∉ cs := by
    intro h
    obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact bits_sRat_ne_nil _ hq'
  obtain ⟨hdeg, hget, hreg, -⟩ := block_step X pre' rest' Xb cs (I.m t) (bits (sNat (I.deg t))) hts' hXb hcs hcap
  rw [hpre'] at hdeg hget hreg
  have hcslen : cs.length = (monomials I.d (I.deg t)).length := by simp [cs, vecToks]
  have hMle : (monomials I.d (I.deg t)).length ≤ cap X := by
    have : cs.length ≤ (cts X).length := by
      rw [hts']; simp only [List.length_append, List.length_cons]; omega
    rw [← hcslen]; exact le_trans this hcap
  have hD : DOf X = I.deg t := by
    unfold DOf
    rw [hdeg, hget, natOf_bits]
    have := succ_le_monomials_length (I.d - 1) (I.deg t)
    rw [Nat.sub_add_cancel hI.one_le_d] at this
    exact min_eq_right (by omega)
  have hcoef : coeffs X = List.ofFn (I.coeff t) := by
    unfold coeffs
    rw [hreg, emptyIdx_first cs rest' hcs, List.take_left' rfl]
    simp [cs, vecToks, List.map_ofFn, Function.comp_def, ratOf_bits]
  have hxs : xsOf X = List.ofFn fun i => (x i : ℚ) := by
    unfold xsOf
    rw [hp, hd, List.map_append, List.take_left' (by simp [intToks])]
    simp [intToks, List.map_ofFn, Function.comp_def, intQ_bits]
  have hrs : rsOf X = List.ofFn fun i => ((r i : ℕ) : ℚ) := by
    unfold rsOf
    rw [hd, hc, List.length_map, hctxlen, show (instToks I).length + 1 + I.d - I.d = (instToks I).length + 1 by omega]
    have : (ctxToks I t r).map bits = ((instToks I ++ [sNat t]).map bits) ++
        (List.ofFn fun i => sNat (r i)).map bits := by simp [ctxToks]
    rw [this, List.drop_left' (by simp), List.take_of_length_le (by simp)]
    simp [List.map_ofFn, Function.comp_def, natOf_bits]
  have hmons : monsOf X = (monomials I.d (I.deg t)).map toL := by
    unfold monsOf
    rw [hd, hD]
    exact mons_eq (cap X) (I.deg t) I.d hMle
  have hcq : cqOf X = cqV I t x := by
    unfold cqOf cqV
    rw [hcoef, hmons, hxs, zip_ofFn_map, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [powProd_ofFn]
  have hsq : sqOf X = sqV I r x := by
    unfold sqOf sqV
    rw [hxs, hrs, hd, zip_ofFn_ofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  unfold evalF
  rw [hp, hd, hk, hcq, hsq, List.take_of_length_le (by simp [intToks, vecToks]), serialize_bits, hgen]
  simp only [bits_append, bits_sRat, join]
  simp [bits, pair_three]

end Spec

end PE

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace RW
open MergeW PE

abbrev encXP : List Bool × ℕ ↪ List Bool := encPair encBits encUnary

def payAfter (x : List Bool) : List Bool := x.drop (4 * fidx x + 2)
def inner (x : List Bool) : List Bool := ctxBits x
def aBits (x : List Bool) : List Bool := payAfter (inner x)
def bBits (x : List Bool) : List Bool := payAfter x
def tagTwo (y : List Bool) : Bool := y.getD 0 false && !(y.getD 1 false)
def bts (x : List Bool) : Toks := tokens ((bBits x).drop 2)
def dd (x : List Bool) : ℕ := dOf (inner x)
def kk (x : List Bool) : ℕ := kOf (inner x)
def tauOf (x : List Bool) : ℕ := min (cap x) (natOf ((cts (inner x)).getD 2 []))

@[fun_prop]
theorem payAfter_pt : ComputableInPolyTime payAfter encBits encBits := by
  unfold payAfter
  exact (ComputableTidilyInPolyTime.bitsDropWithInput (ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => 4 * fidx x + 2) encBits encUnary).tidy).computableInPolyTime

@[fun_prop]
theorem inner_pt : ComputableInPolyTime inner encBits encBits := ctxBits_pt

@[fun_prop]
theorem aBits_pt : ComputableInPolyTime aBits encBits encBits := payAfter_pt.comp inner_pt

@[fun_prop]
theorem bBits_pt : ComputableInPolyTime bBits encBits encBits := payAfter_pt

@[fun_prop]
theorem tagTwo_pt : ComputableInPolyTime tagTwo encBits encBool := by
  unfold tagTwo
  fun_prop

@[fun_prop]
theorem bts_pt : ComputableInPolyTime bts encBits (encList encBits) := by
  unfold bts
  exact tokens_pt.comp (ComputableTidilyInPolyTime.bitsDropWithInput bBits_pt.tidy
    (ComputableInPolyTime.const 2).tidy).computableInPolyTime

@[fun_prop]
theorem dd_pt : ComputableInPolyTime dd encBits encUnary := dOf_pt.comp inner_pt

@[fun_prop]
theorem kk_pt : ComputableInPolyTime kk encBits encUnary := kOf_pt.comp inner_pt

@[fun_prop]
theorem tauOf_pt : ComputableInPolyTime tauOf encBits encUnary :=
  capNat_pt cap_pt (getD_pt (cts_pt.comp inner_pt) (ComputableInPolyTime.const 2))

/-! instance side, for a type index -/

def posAt (p : List Bool × ℕ) : ℕ := (fun q => posStep (p.1, q))^[p.2] 3
def DAt (p : List Bool × ℕ) : ℕ := min (cap p.1) (natOf ((cts p.1).getD (degIdx (p.1, posAt p)) []))
def coeffsAt (p : List Bool × ℕ) : List ℚ :=
  ((coeffRegion (p.1, posAt p)).take (emptyIdx (coeffRegion (p.1, posAt p)))).map ratOf
def monsAt (p : List Bool × ℕ) : List (List ℕ) :=
  ((fun S => monStep (cap p.1, S))^[dOf p.1] [([], DAt p)]).map Prod.fst

lemma posAtIter_le (p : List Bool × ℕ) (i : ℕ) : (fun q => posStep (p.1, q))^[i] 3 ≤ cap p.1 + 3 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)

theorem fstP_pt {β : Type} {encB : β ↪ List Bool} {f : List Bool → β}
    (hf : ComputableInPolyTime f encBits encB) :
    ComputableInPolyTime (fun p : List Bool × ℕ => f p.1) encXP encB :=
  hf.comp (g := fun p : List Bool × ℕ => p.1) (by fun_prop)

@[fun_prop]
theorem posAt_pt : ComputableInPolyTime posAt encXP encUnary := by
  unfold posAt
  refine (ComputableTidilyInPolyTime.iterateWith (par := fun p : List Bool × ℕ => p.1)
    (count := fun p : List Bool × ℕ => p.2)
    (step := fun x s => posStep (x, s)) (bound := fun p => p.1.length + 3)
    (fstP_pt ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXP encUnary).tidy
    (ComputableInPolyTime.const 3).tidy posStep_pt.tidy
    (PolyBounded.of_forall_le 3 1 (fun p => ?_)) ?_).computableInPolyTime
  · simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, pow_one]; omega
  · intro p i _
    simpa [cap] using posAtIter_le p i

theorem pairAt_pt : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1, posAt p)) encXP encXP :=
  ComputableInPolyTime.prod (fstP_pt ComputableInPolyTime.id') posAt_pt

@[fun_prop]
theorem DAt_pt : ComputableInPolyTime DAt encXP encUnary :=
  capNat_pt (fstP_pt cap_pt) (getD_pt (fstP_pt cts_pt) (degIdx_pt.comp pairAt_pt))

@[fun_prop]
theorem coeffsAt_pt : ComputableInPolyTime coeffsAt encXP (encList encRat) := by
  unfold coeffsAt
  have hr : ComputableInPolyTime (fun p : List Bool × ℕ => coeffRegion (p.1, posAt p)) encXP (encList encBits) :=
    coeffRegion_pt.comp pairAt_pt
  have ht := ComputableTidilyInPolyTime.listTakeWithInput hr.tidy (emptyIdx_pt hr).tidy
  exact ((ComputableTidilyInPolyTime.map ratOf_pt.tidy).comp ht).computableInPolyTime

theorem monIterAt_pt : ComputableInPolyTime
    (fun p : List Bool × ℕ => (fun S => monStep (cap p.1, S))^[dOf p.1] [([], DAt p)]) encXP encMSt := by
  have hinit : ComputableInPolyTime (fun p : List Bool × ℕ => ([([], DAt p)] : MSt)) encXP encMSt := by
    have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => (([] : List ℕ), DAt p)) encXP
        (encPair (encList encUnary) encUnary) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const []) DAt_pt
    exact (ComputableTidilyInPolyTime.cons' h1.tidy (ComputableInPolyTime.const []).tidy).computableInPolyTime
  refine ((ComputableTidilyInPolyTime.iterateWith_spec (par := fun p : List Bool × ℕ => cap p.1)
    (count := fun p : List Bool × ℕ => dOf p.1)
    (init := fun p : List Bool × ℕ => ([([], DAt p)] : MSt)) (step := fun c S => monStep (c, S))
    (fstP_pt cap_pt).tidy (fstP_pt dOf_pt).tidy hinit.tidy monStep_pt.tidy
    (fun p i S => MInv (DAt p) (cap p.1) i S) ?_ ?_
    (size := fun p => (p.1.length + 1) * (2 * (2 * (p.1.length * (2 * p.1.length + 1)) + 1 + p.1.length) + 1))
    ?_ ?_).1).computableInPolyTime
  · intro p
    refine ⟨by simp, ?_⟩
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    simp
  · intro p i S _ h
    exact MInv_step _ _ _ _ h
  · refine PolyBounded.of_forall_le 9 3 (fun p => ?_)
    have hle : p.1.length ≤ (encXP p).length := by
      simp only [length_encPair, encBits_apply]; omega
    have h : 2 * (2 * (p.1.length * (2 * p.1.length + 1)) + 1 + p.1.length) + 1 ≤ 9 * (p.1.length + 1) ^ 2 := by
      nlinarith [Nat.zero_le p.1.length]
    calc (p.1.length + 1) * (2 * (2 * (p.1.length * (2 * p.1.length + 1)) + 1 + p.1.length) + 1)
        ≤ (p.1.length + 1) * (9 * (p.1.length + 1) ^ 2) := Nat.mul_le_mul_left _ h
      _ = 9 * (p.1.length + 1) ^ 3 := by ring
      _ ≤ 9 * ((encXP p).length + 1) ^ 3 := by gcongr
  · intro p i S hi h
    refine le_trans (MInv_size _ _ _ _ h) ?_
    have hD : DAt p ≤ p.1.length := min_le_left _ _
    have hd : dOf p.1 ≤ p.1.length := min_le_left _ _
    have hi' : i ≤ p.1.length := le_trans hi hd
    simp only [cap]
    gcongr

@[fun_prop]
theorem monsAt_pt : ComputableInPolyTime monsAt encXP (encList (encList encUnary)) := by
  unfold monsAt
  exact ((ComputableTidilyInPolyTime.map (f := Prod.fst)
    (by fun_prop : ComputableInPolyTime (Prod.fst : List ℕ × ℕ → List ℕ)
      (encPair (encList encUnary) encUnary) (encList encUnary)).tidy).comp monIterAt_pt.tidy).computableInPolyTime

abbrev encPQ : (List Bool × ℕ) × List ℚ ↪ List Bool := encPair encXP (encList encRat)

def polyAt (q : (List Bool × ℕ) × List ℚ) : ℚ :=
  (((coeffsAt q.1).zip (monsAt q.1)).map fun ce => ce.1 * powProd (q.2, ce.2)).sum

@[fun_prop]
theorem polyAt_pt : ComputableInPolyTime polyAt encPQ encRat := by
  unfold polyAt
  have hz : ComputableInPolyTime (fun q : (List Bool × ℕ) × List ℚ => (coeffsAt q.1).zip (monsAt q.1)) encPQ
      (encList (encPair encRat (encList encUnary))) :=
    (ComputableInPolyTime.zip encRat (encList encUnary)).comp
      (ComputableInPolyTime.prod
        (coeffsAt_pt.comp (g := fun q : (List Bool × ℕ) × List ℚ => q.1) (by fun_prop))
        (monsAt_pt.comp (g := fun q : (List Bool × ℕ) × List ℚ => q.1) (by fun_prop)))
  have hf : ComputableInPolyTime (fun r : ((List Bool × ℕ) × List ℚ) × (ℚ × List ℕ) =>
      r.2.1 * powProd (r.1.2, r.2.2)) (encPair encPQ (encPair encRat (encList encUnary))) encRat := by
    have hx : ComputableInPolyTime (fun r : ((List Bool × ℕ) × List ℚ) × (ℚ × List ℕ) => r.1.2)
        (encPair encPQ (encPair encRat (encList encUnary))) (encList encRat) := by fun_prop
    have he : ComputableInPolyTime (fun r : ((List Bool × ℕ) × List ℚ) × (ℚ × List ℕ) => r.2.2)
        (encPair encPQ (encPair encRat (encList encUnary))) (encList encUnary) := by fun_prop
    have hc : ComputableInPolyTime (fun r : ((List Bool × ℕ) × List ℚ) × (ℚ × List ℕ) => r.2.1)
        (encPair encPQ (encPair encRat (encList encUnary))) encRat := by fun_prop
    exact ComputableInPolyTime.rat_mul' hc (powProd_pt.comp (ComputableInPolyTime.prod hx he))
  exact ComputableInPolyTime.rat_sum'
    (ComputableTidilyInPolyTime.mapWithInput (f := fun (q : (List Bool × ℕ) × List ℚ) (ce : ℚ × List ℕ) =>
      ce.1 * powProd (q.2, ce.2)) hz.tidy hf.tidy).computableInPolyTime

/-! certificate side -/

def cstep (p : List Bool × ℕ) : ℕ :=
  min (cap p.1) (p.2 + 1 + min (cap p.1) (natOf ((bts p.1).getD p.2 [])) * (dd p.1 + kk p.1 + 1))
def cposAt (p : List Bool × ℕ) : ℕ :=
  (fun q => cstep (p.1, q))^[p.2] (min (cap p.1) (dd p.1 + kk p.1))
def lenAt (p : List Bool × ℕ) : ℕ := min (cap p.1) (natOf ((bts p.1).getD (cposAt p) []))
def entsAt (p : List Bool × ℕ) : List Toks :=
  (List.range (lenAt p)).map fun i =>
    ((bts p.1).drop (cposAt p + 1 + i * (dd p.1 + kk p.1 + 1))).take (dd p.1 + kk p.1 + 1)

@[fun_prop]
theorem cstep_pt : ComputableInPolyTime cstep encXP encUnary := by
  unfold cstep
  have h1 := fstP_pt cap_pt
  have h2 := fstP_pt dd_pt
  have h3 := fstP_pt kk_pt
  have h4 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXP encUnary := by fun_prop
  have h5 : ComputableInPolyTime (fun p : List Bool × ℕ => min (cap p.1) (natOf ((bts p.1).getD p.2 [])))
      encXP encUnary := capNat_pt h1 (getD_pt (fstP_pt bts_pt) h4)
  fun_prop

lemma cposIter_le (p : List Bool × ℕ) (i : ℕ) :
    (fun q => cstep (p.1, q))^[i] (min (cap p.1) (dd p.1 + kk p.1)) ≤ cap p.1 := by
  cases i with
  | zero => exact min_le_left _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact min_le_left _ _

@[fun_prop]
theorem cposAt_pt : ComputableInPolyTime cposAt encXP encUnary := by
  unfold cposAt
  have hinit : ComputableInPolyTime (fun p : List Bool × ℕ => min (cap p.1) (dd p.1 + kk p.1)) encXP encUnary := by
    have h1 := fstP_pt cap_pt
    have h2 := fstP_pt dd_pt
    have h3 := fstP_pt kk_pt
    fun_prop
  refine (ComputableTidilyInPolyTime.iterateWith (par := fun p : List Bool × ℕ => p.1)
    (count := fun p : List Bool × ℕ => p.2)
    (step := fun x s => cstep (x, s)) (bound := fun p => p.1.length)
    (fstP_pt ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXP encUnary).tidy
    hinit.tidy cstep_pt.tidy
    (PolyBounded.of_forall_le 1 1 (fun p => ?_)) ?_).computableInPolyTime
  · simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, pow_one]; omega
  · intro p i _
    simpa [cap] using cposIter_le p i

theorem pairC_pt : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1, cposAt p)) encXP encXP :=
  ComputableInPolyTime.prod (fstP_pt ComputableInPolyTime.id') cposAt_pt

@[fun_prop]
theorem lenAt_pt : ComputableInPolyTime lenAt encXP encUnary :=
  capNat_pt (fstP_pt cap_pt) (getD_pt (fstP_pt bts_pt) cposAt_pt)

@[fun_prop]
theorem entsAt_pt : ComputableInPolyTime entsAt encXP (encList (encList encBits)) := by
  unfold entsAt
  have hr : ComputableInPolyTime (fun p : List Bool × ℕ => List.range (lenAt p)) encXP (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp lenAt_pt
  have hf : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      ((bts q.1.1).drop (cposAt q.1 + 1 + q.2 * (dd q.1.1 + kk q.1.1 + 1))).take (dd q.1.1 + kk q.1.1 + 1))
      (encPair encXP encUnary) (encList encBits) := by
    have hd : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => dd q.1.1) (encPair encXP encUnary) encUnary :=
      dd_pt.comp (g := fun q : (List Bool × ℕ) × ℕ => q.1.1) (by fun_prop)
    have hk : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => kk q.1.1) (encPair encXP encUnary) encUnary :=
      kk_pt.comp (g := fun q : (List Bool × ℕ) × ℕ => q.1.1) (by fun_prop)
    have hc : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => cposAt q.1) (encPair encXP encUnary) encUnary :=
      cposAt_pt.comp (g := fun q : (List Bool × ℕ) × ℕ => q.1) (by fun_prop)
    have hq : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) (encPair encXP encUnary) encUnary := by
      fun_prop
    have hl : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => bts q.1.1) (encPair encXP encUnary)
        (encList encBits) := bts_pt.comp (g := fun q : (List Bool × ℕ) × ℕ => q.1.1) (by fun_prop)
    have h1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => cposAt q.1 + 1 + q.2 * (dd q.1.1 + kk q.1.1 + 1))
        (encPair encXP encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => dd q.1.1 + kk q.1.1 + 1)
        (encPair encXP encUnary) encUnary := by fun_prop
    exact (ComputableTidilyInPolyTime.listTakeWithInput
      (ComputableTidilyInPolyTime.listDropWithInput hl.tidy h1.tidy) h2.tidy).computableInPolyTime
  exact (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (p : List Bool × ℕ) i => ((bts p.1).drop (cposAt p + 1 + i * (dd p.1 + kk p.1 + 1))).take
      (dd p.1 + kk p.1 + 1)) hr.tidy hf.tidy).computableInPolyTime

abbrev encPE : (List Bool × ℕ) × Toks ↪ List Bool := encPair encXP (encList encBits)

def entCost (q : (List Bool × ℕ) × Toks) : ℚ :=
  ((natOf (q.2.getD (dd q.1.1 + kk q.1.1) []) : ℕ) : ℚ) *
    polyAt ((inner q.1.1, q.1.2), (q.2.take (dd q.1.1)).map intQ)

@[fun_prop]
theorem entCost_pt : ComputableInPolyTime entCost encPE encRat := by
  unfold entCost
  have hd : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks => dd q.1.1) encPE encUnary :=
    dd_pt.comp (g := fun q : (List Bool × ℕ) × Toks => q.1.1) (by fun_prop)
  have hk : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks => kk q.1.1) encPE encUnary :=
    kk_pt.comp (g := fun q : (List Bool × ℕ) × Toks => q.1.1) (by fun_prop)
  have he : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks => q.2) encPE (encList encBits) := by fun_prop
  have hmu : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks =>
      ((natOf (q.2.getD (dd q.1.1 + kk q.1.1) []) : ℕ) : ℚ)) encPE encRat :=
    ComputableInPolyTime.rat_natCast' (natOf_pt.comp (getD_pt he (by fun_prop)))
  have hxs : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks => (q.2.take (dd q.1.1)).map intQ) encPE
      (encList encRat) :=
    ((ComputableTidilyInPolyTime.map intQ_pt.tidy).comp
      (ComputableTidilyInPolyTime.listTakeWithInput he.tidy hd.tidy)).computableInPolyTime
  have hin : ComputableInPolyTime (fun q : (List Bool × ℕ) × Toks => (inner q.1.1, q.1.2)) encPE encXP :=
    ComputableInPolyTime.prod (inner_pt.comp (g := fun q : (List Bool × ℕ) × Toks => q.1.1) (by fun_prop))
      (by fun_prop)
  exact ComputableInPolyTime.rat_mul' hmu (polyAt_pt.comp (ComputableInPolyTime.prod hin hxs))

def typeCost (p : List Bool × ℕ) : ℚ := ((entsAt p).map fun e => entCost (p, e)).sum

@[fun_prop]
theorem typeCost_pt : ComputableInPolyTime typeCost encXP encRat := by
  unfold typeCost
  exact ComputableInPolyTime.rat_sum'
    (ComputableTidilyInPolyTime.mapWithInput (f := fun (p : List Bool × ℕ) (e : Toks) => entCost (p, e))
      entsAt_pt.tidy entCost_pt.tidy).computableInPolyTime

def total (x : List Bool) : ℚ := ((List.range (tauOf x)).map fun s => typeCost (x, s)).sum

@[fun_prop]
theorem total_pt : ComputableInPolyTime total encBits encRat := by
  unfold total
  have hr : ComputableInPolyTime (fun x : List Bool => List.range (tauOf x)) encBits (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp tauOf_pt
  exact ComputableInPolyTime.rat_sum'
    (ComputableTidilyInPolyTime.mapWithInput (f := fun (x : List Bool) (s : ℕ) => typeCost (x, s))
      hr.tidy typeCost_pt.tidy).computableInPolyTime

def resolveF (x : List Bool) : List Bool :=
  if tagTwo (aBits x) then
    (if tagTwo (bBits x) && decide (total x < 0) then [false, true] else aBits x)
  else [false, false]

theorem resolveF_pt : ComputableInPolyTime resolveF encBits encBits := by
  unfold resolveF
  have h1 : ComputableInPolyTime (fun x : List Bool => tagTwo (aBits x)) encBits encBool := tagTwo_pt.comp aBits_pt
  have h2 : ComputableInPolyTime (fun x : List Bool => tagTwo (bBits x)) encBits encBool := tagTwo_pt.comp bBits_pt
  have h3 : ComputableInPolyTime (fun x : List Bool => decide (total x < 0)) encBits encBool :=
    ComputableInPolyTime.rat_lt' total_pt (ComputableInPolyTime.const 0)
  have h4 : ComputableInPolyTime (fun x : List Bool => tagTwo (bBits x) && decide (total x < 0)) encBits encBool := by
    fun_prop
  exact ComputableInPolyTime.ite' h1
    (ComputableInPolyTime.ite' h4 (ComputableInPolyTime.const _) aBits_pt) (ComputableInPolyTime.const _)

end RW

open Turing Turing.MultiTapeTM

namespace RW
open MergeW PE IntConeFPT

lemma bits_frame1 (ctx pay : List Sym) :
    bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: pay) =
      (ctx.map quad).flatten ++ ([false, true] ++ bits pay) := by
  have h1 : bits (ctx.flatMap fun s => [(0 : Sym), s]) = (ctx.map quad).flatten := by
    induction ctx with
    | nil => rfl
    | cons s ctx ih =>
      simp only [List.flatMap_cons, bits_append, ih, List.map_cons, List.flatten_cons]
      rfl
  rw [bits_append, h1]
  rfl

theorem unframe1 (ctx : List Sym) (p0 : Sym) (pay : List Sym) :
    ctxBits (bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: p0 :: pay)) = bits ctx ∧
    payAfter (bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: p0 :: pay)) = bits (p0 :: pay) := by
  set x := bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: p0 :: pay) with hx
  have hxe : x = (ctx.map quad).flatten ++ ([false, true] ++ bits (p0 :: pay)) := bits_frame1 ctx (p0 :: pay)
  have hxe' : x = (ctx.map quad).flatten ++ (([false, true] ++ pair p0) ++ bits pay) := by
    rw [hxe]; simp [List.append_assoc]
  have hlen : x.length = 4 * ctx.length + 4 + 2 * pay.length := by
    rw [hxe', List.length_append, quad_flatten_length, List.length_append, bits_length]
    simp [pair]; omega
  obtain ⟨R, hR⟩ : ∃ R, rows4 x = ctx.map quad ++ ([false, true] ++ pair p0) :: R := by
    unfold rows4
    rw [hlen, show (4 * ctx.length + 4 + 2 * pay.length) / 4 = ctx.length + (pay.length / 2 + 1) by omega,
      hxe', rows4_append, Cslib.BitString.listRows_succ_append _ _ (by simp [pair])]
    exact ⟨_, rfl⟩
  have hfidx : fidx x = ctx.length := by
    unfold fidx marks
    rw [hR, List.map_append, List.map_cons]
    have := idxOf_first ([true] : List Bool) ((ctx.map quad).map fun r => [r.getD 1 false])
      (R.map fun r => [r.getD 1 false]) (by simp [quad])
    simpa using this
  constructor
  · unfold ctxBits
    rw [hfidx, hR, List.take_left' (by simp)]
    simp [bits, List.flatMap_map, quad]
  · unfold payAfter
    rw [hfidx, hxe, ← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, quad_flatten_length]; rfl)

/-! ### Encoded outputs -/

section Out
variable {d k : ℕ}

def entT (e : (Fin d → ℤ) × (Fin k → ℚ) × ℕ) : List (List Sym) :=
  intToks e.1 ++ vecToks e.2.1 ++ [sNat e.2.2]

def certToks (c : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ)) : List (List Sym) :=
  sNat c.length :: c.flatMap entT

lemma encCert_join (c : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ)) : encCert c = join (certToks c) := by
  unfold encCert certToks
  rw [join_cons', join_flatMap]
  congr 1
  apply List.flatMap_congr
  intro e _
  simp [entT, join_append, encIntVec_join, encVec_join, List.append_assoc]

lemma No3.cert (c : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ)) : No3 (certToks c) :=
  No3.cons (three_not_mem_sNat _) (No3.flatMap fun e =>
    ((No3.int _).append (No3.vec _)).append (No3.cons (three_not_mem_sNat _) No3.nil))

lemma entT_length (e : (Fin d → ℤ) × (Fin k → ℚ) × ℕ) : (entT e).length = d + k + 1 := by
  simp [entT, intToks, vecToks]; omega

end Out

def outToks (I : Instance) (y : Fin I.d → ℚ) (v : Fin I.k → ℚ) (cert : Cert I) : List (List Sym) :=
  vecToks y ++ vecToks v ++ (List.finRange I.τ).flatMap fun t => certToks (cert t)

lemma encOutput_optimal (I : Instance) (y : Fin I.d → ℚ) (v : Fin I.k → ℚ) (cert : Cert I) :
    encOutput (Output.optimal y v cert) = 2 :: join (outToks I y v cert) := by
  show [2] ++ OnlineCRS.Combine.encVec y ++ OnlineCRS.Combine.encVec v ++
      (List.finRange I.τ).flatMap (fun t => encCert (cert t)) = _
  unfold outToks
  rw [join_append, join_append, join_flatMap, encVec_join, encVec_join]
  simp only [encCert_join, List.cons_append, List.nil_append, List.append_assoc]

lemma No3.out (I : Instance) (y : Fin I.d → ℚ) (v : Fin I.k → ℚ) (cert : Cert I) :
    No3 (outToks I y v cert) :=
  ((No3.vec _).append (No3.vec _)).append (No3.flatMap fun t => No3.cert _)

lemma encOutput_ne_nil {I : Instance} (o : Output I) : ∃ p0 pay, encOutput o = p0 :: pay := by
  cases o with
  | infeasible => exact ⟨_, _, rfl⟩
  | unbounded => exact ⟨_, _, rfl⟩
  | optimal y v cert => exact ⟨_, _, encOutput_optimal I y v cert⟩

end RW

open Turing Turing.MultiTapeTM

namespace RW
open MergeW PE IntConeFPT

/-- Generic block iteration. -/
theorem gen_iter (step : ℕ → ℕ) (ts pre rest : Toks) (Bs : List Toks)
    (h : ∀ (pre' B rest' : Toks), B ∈ Bs → ts = pre' ++ B ++ rest' → step pre'.length = pre'.length + B.length)
    (hts : ts = pre ++ Bs.flatten ++ rest) :
    ∀ s ≤ Bs.length, step^[s] pre.length = pre.length + (Bs.take s).flatten.length := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hlt : s < Bs.length := by omega
    have hsplit : Bs = Bs.take s ++ Bs[s] :: Bs.drop (s + 1) := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    have hts' : ts = (pre ++ (Bs.take s).flatten) ++ Bs[s] ++ ((Bs.drop (s + 1)).flatten ++ rest) := by
      have hfl : Bs.flatten = (Bs.take s).flatten ++ (Bs[s] ++ (Bs.drop (s + 1)).flatten) := by
        refine (congrArg List.flatten hsplit).trans ?_
        rw [List.flatten_append, List.flatten_cons]
      rw [hts, hfl]
      simp [List.append_assoc]
    have := h (pre ++ (Bs.take s).flatten) Bs[s] ((Bs.drop (s + 1)).flatten ++ rest)
      (List.getElem_mem hlt) hts'
    rw [List.length_append] at this
    rw [this, List.take_succ_eq_append_getElem hlt, List.flatten_append, List.length_append,
      List.flatten_singleton]
    omega

theorem inst_facts (I : Instance) (hI : I.Valid) (X : List Bool)
    (hc : cts X = (instToks I).map bits) (hcap : (cts X).length ≤ cap X)
    (hd : dOf X = I.d) (hk : kOf X = I.k) (t : Fin I.τ) :
    DAt (X, t) = I.deg t ∧ coeffsAt (X, t) = List.ofFn (I.coeff t) ∧
      monsAt (X, t) = (monomials I.d (I.deg t)).map toL := by
  let pre : Toks := [bits (sNat I.d), bits (sNat I.k), bits (sNat I.τ)]
  let Bs : List Toks := (List.finRange I.τ).map fun s => (blockToks I s).map bits
  let rest : Toks := (tailToks I).map bits
  have hts : cts X = pre ++ Bs.flatten ++ rest := by
    rw [hc]
    simp only [instToks, List.map_append, List.map_cons, List.map_nil, pre, Bs,
      rest, List.flatMap_def, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.map_flatten, List.map_map]
    rfl
  have hBlen : Bs.length = I.τ := by simp [Bs]
  have hBs : ∀ B ∈ Bs, IsBlock (dOf X) (kOf X) B := by
    intro B hB
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
    refine ⟨I.m s, (blockX I s).map bits, (vecToks (I.coeff s)).map bits, bits (sNat (I.deg s)), ?_, ?_, ?_⟩
    · simp [blockToks]
    · rw [hd, hk]
      simp [blockX, matToks_length, vecToks_length]
      ring
    · intro h
      obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
      exact bits_sRat_ne_nil _ hq'
  have hpos : posAt (X, t) = pre.length + (Bs.take t).flatten.length := by
    unfold posAt
    exact pos_iter X pre rest Bs hBs hts hcap t (by rw [hBlen]; exact t.2.le)
  have htlt : (t : ℕ) < Bs.length := by rw [hBlen]; exact t.2
  have hBt : Bs[(t : ℕ)] = (blockToks I t).map bits := by simp [Bs]
  let pre' : Toks := pre ++ (Bs.take t).flatten
  let rest' : Toks := (Bs.drop (t + 1)).flatten ++ rest
  let Xb : Toks := (blockX I t).map bits
  let cs : Toks := (vecToks (I.coeff t)).map bits
  have hpre' : pre'.length = posAt (X, t) := by rw [hpos]; simp [pre']
  have hts' : cts X = pre' ++ (bits (sNat (I.m t)) :: (Xb ++ bits (sNat (I.deg t)) :: (cs ++ [[]]))) ++ rest' := by
    have hfl : Bs.flatten = (Bs.take t).flatten ++ (Bs[(t : ℕ)] ++ (Bs.drop (t + 1)).flatten) := by
      have hsplit : Bs = Bs.take t ++ Bs[(t : ℕ)] :: Bs.drop (t + 1) := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      refine (congrArg List.flatten hsplit).trans ?_
      rw [List.flatten_append, List.flatten_cons]
    rw [hts, hfl, hBt]
    simp [pre', rest', Xb, cs, blockToks, List.append_assoc]
  have hXb : Xb.length = I.m t * (dOf X + 1) + I.m t * (kOf X + 1) + I.m t + 1 := by
    rw [hd, hk]
    simp [Xb, blockX, matToks_length, vecToks_length]
    ring
  have hcs : ([] : List Bool) ∉ cs := by
    intro h
    obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact bits_sRat_ne_nil _ hq'
  obtain ⟨hdeg, hget, hreg, -⟩ := block_step X pre' rest' Xb cs (I.m t) (bits (sNat (I.deg t))) hts' hXb hcs hcap
  rw [hpre'] at hdeg hget hreg
  have hcslen : cs.length = (monomials I.d (I.deg t)).length := by simp [cs, vecToks]
  have hMle : (monomials I.d (I.deg t)).length ≤ cap X := by
    have : cs.length ≤ (cts X).length := by
      rw [hts']; simp only [List.length_append, List.length_cons]; omega
    rw [← hcslen]; exact le_trans this hcap
  have hD : DAt (X, t) = I.deg t := by
    unfold DAt
    show min (cap X) (natOf ((cts X).getD (degIdx (X, posAt (X, t))) [])) = _
    rw [hdeg, hget, natOf_bits]
    have := succ_le_monomials_length (I.d - 1) (I.deg t)
    rw [Nat.sub_add_cancel hI.one_le_d] at this
    exact min_eq_right (by omega)
  refine ⟨hD, ?_, ?_⟩
  · unfold coeffsAt
    show ((coeffRegion (X, posAt (X, t))).take (emptyIdx (coeffRegion (X, posAt (X, t))))).map ratOf = _
    rw [hreg, emptyIdx_first cs rest' hcs, List.take_left' rfl]
    simp [cs, vecToks, List.map_ofFn, Function.comp_def, ratOf_bits]
  · unfold monsAt
    show ((fun S => monStep (cap X, S))^[dOf X] [([], DAt (X, t))]).map Prod.fst = _
    rw [hd, hD]
    exact mons_eq (cap X) (I.deg t) I.d hMle

theorem polyAt_eq (I : Instance) (hI : I.Valid) (X : List Bool)
    (hc : cts X = (instToks I).map bits) (hcap : (cts X).length ≤ cap X)
    (hd : dOf X = I.d) (hk : kOf X = I.k) (t : Fin I.τ) (x : Fin I.d → ℤ) :
    polyAt ((X, (t : ℕ)), List.ofFn fun i => (x i : ℚ)) = ratEvalF I t x := by
  obtain ⟨-, hco, hmo⟩ := inst_facts I hI X hc hcap hd hk t
  unfold polyAt ratEvalF
  show (((coeffsAt (X, t)).zip (monsAt (X, t))).map fun ce =>
    ce.1 * powProd ((List.ofFn fun i => (x i : ℚ)), ce.2)).sum = _
  rw [hco, hmo, zip_ofFn_map, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [powProd_ofFn]

end RW

open Turing Turing.MultiTapeTM

namespace RW
open MergeW PE IntConeFPT

lemma chunks_append {α : Type} (w : ℕ) (l : List (List α)) (r : List α) (hl : ∀ c ∈ l, c.length = w) :
    (List.range l.length).map (fun i => ((l.flatten ++ r).drop (i * w)).take w) = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc : c.length = w := hl c (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons,
      List.append_assoc]
    congr 1
    · simp [← hc]
    · conv_rhs => rw [← ih (fun c' h => hl c' (by simp [h]))]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      rw [show (i + 1) * w = c.length + i * w by rw [hc]; ring, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]

lemma sum_range_map {n : ℕ} (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

lemma flatMap_entT_length {d k : ℕ} (c : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ)) :
    (c.flatMap entT).length = c.length * (d + k + 1) := by
  induction c with
  | nil => simp
  | cons e c ih => simp [List.flatMap_cons, entT_length, ih]; ring

theorem cert_facts (J : Instance) (x : List Bool) (y : Fin J.d → ℚ) (v : Fin J.k → ℚ) (cert : Cert J)
    (hb : bts x = (outToks J y v cert).map bits) (hcap : (bts x).length ≤ cap x)
    (hd : dd x = J.d) (hk : kk x = J.k) (s : Fin J.τ) :
    entsAt (x, s) = (cert s).map fun e => (entT e).map bits := by
  let pre : Toks := (vecToks y ++ vecToks v).map bits
  let CBs : List Toks := (List.finRange J.τ).map fun t => (certToks (cert t)).map bits
  have hprelen : pre.length = J.d + J.k := by simp [pre, vecToks]
  have hts : bts x = pre ++ CBs.flatten ++ [] := by
    rw [hb]
    simp only [outToks, List.map_append, pre, CBs, List.flatMap_def, List.append_nil]
    rw [List.map_flatten, List.map_map]
    rfl
  have hCBlen : CBs.length = J.τ := by simp [CBs]
  have hstep : ∀ (pre' B rest' : Toks), B ∈ CBs → bts x = pre' ++ B ++ rest' →
      (fun q => cstep (x, q)) pre'.length = pre'.length + B.length := by
    intro pre' B rest' hB hsplit
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB
    have hBl : ((certToks (cert t)).map bits).length = 1 + (cert t).length * (J.d + J.k + 1) := by
      simp only [certToks, List.map_cons, List.length_cons, List.length_map, flatMap_entT_length]; omega
    have hlen : (bts x).length = pre'.length + (1 + (cert t).length * (J.d + J.k + 1)) + rest'.length := by
      rw [hsplit]; simp only [List.length_append, hBl]
    have hget : (bts x).getD pre'.length [] = bits (sNat (cert t).length) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right le_rfl]
      simp [certToks]
    have hle : (cert t).length ≤ (cert t).length * (J.d + J.k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    show cstep (x, pre'.length) = _
    unfold cstep
    simp only [hget, natOf_bits, hd, hk]
    rw [min_eq_right (a := cap x) (b := (cert t).length) (by omega), hBl,
      show pre'.length + (1 + (cert t).length * (J.d + J.k + 1)) =
        pre'.length + 1 + (cert t).length * (J.d + J.k + 1) by omega]
    exact min_eq_right (by omega)
  have hinit : min (cap x) (dd x + kk x) = pre.length := by
    rw [hd, hk, hprelen]
    have : pre.length ≤ (bts x).length := by rw [hts]; simp only [List.length_append]; omega
    exact min_eq_right (by omega)
  have hpos : cposAt (x, s) = pre.length + (CBs.take s).flatten.length := by
    unfold cposAt
    show (fun q => cstep (x, q))^[(s : ℕ)] (min (cap x) (dd x + kk x)) = _
    rw [hinit]
    exact gen_iter _ (bts x) pre [] CBs hstep hts s (by rw [hCBlen]; exact s.2.le)
  have hslt : (s : ℕ) < CBs.length := by rw [hCBlen]; exact s.2
  have hBs : CBs[(s : ℕ)] = (certToks (cert s)).map bits := by simp [CBs]
  let E : List Toks := (cert s).map fun e => (entT e).map bits
  have hsplit : bts x = ((pre ++ (CBs.take s).flatten) ++ [bits (sNat (cert s).length)]) ++
      (E.flatten ++ (CBs.drop (s + 1)).flatten) := by
    have hfl : CBs.flatten = (CBs.take s).flatten ++ (CBs[(s : ℕ)] ++ (CBs.drop (s + 1)).flatten) := by
      have h0 : CBs = CBs.take s ++ CBs[(s : ℕ)] :: CBs.drop (s + 1) := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      refine (congrArg List.flatten h0).trans ?_
      rw [List.flatten_append, List.flatten_cons]
    have hE : (certToks (cert s)).map bits = bits (sNat (cert s).length) :: E.flatten := by
      simp only [certToks, E, List.map_cons, List.flatMap_def]
      rw [List.map_flatten, List.map_map]
      rfl
    rw [hts, hfl, hBs, hE]
    simp [List.append_assoc]
  have hplen : ((pre ++ (CBs.take s).flatten) ++ [bits (sNat (cert s).length)]).length = cposAt (x, s) + 1 := by
    rw [hpos, List.length_append, List.length_append]; rfl
  have hlenAt : lenAt (x, s) = (cert s).length := by
    unfold lenAt
    have hget : (bts x).getD (cposAt (x, s)) [] = bits (sNat (cert s).length) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hplen]; omega),
        List.getElem?_append_right (by rw [hpos]; simp)]
      simp [hpos]
    show min (cap x) (natOf ((bts x).getD (cposAt (x, s)) [])) = _
    rw [hget, natOf_bits]
    have hEl : (cert s).length ≤ E.flatten.length := by
      have : E.flatten.length = (cert s).length * (J.d + J.k + 1) := by
        have hEf : E.flatten = ((cert s).flatMap entT).map bits := by
          simp only [E, List.flatMap_def]
          rw [List.map_flatten, List.map_map]
          rfl
        rw [hEf, List.length_map, flatMap_entT_length]
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : E.flatten.length ≤ (bts x).length := by
      rw [hsplit]; simp only [List.length_append]; omega
    exact min_eq_right (by omega)
  unfold entsAt
  show (List.range (lenAt (x, s))).map (fun i =>
    ((bts x).drop (cposAt (x, s) + 1 + i * (dd x + kk x + 1))).take (dd x + kk x + 1)) = _
  rw [hlenAt, hd, hk]
  have hdrop : ∀ i, (bts x).drop (cposAt (x, s) + 1 + i * (J.d + J.k + 1)) =
      (E.flatten ++ (CBs.drop (s + 1)).flatten).drop (i * (J.d + J.k + 1)) := by
    intro i
    rw [← List.drop_drop, hsplit, List.drop_left' hplen]
  simp only [hdrop]
  have := chunks_append (J.d + J.k + 1) E ((CBs.drop (s + 1)).flatten) (by
    intro c hc
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    simp [entT_length])
  simpa [E] using this

end RW

open Turing Turing.MultiTapeTM

namespace RW
open MergeW PE IntConeFPT

lemma tau_le_instToks (I : Instance) : I.τ ≤ (instToks I).length := by
  have h1 : I.τ ≤ ((List.finRange I.τ).flatMap (blockToks I)).length := by
    rw [List.length_flatMap]
    calc I.τ = ((List.finRange I.τ).map fun _ => 1).sum := by simp
      _ ≤ ((List.finRange I.τ).map fun s => (blockToks I s).length).sum :=
        List.sum_le_sum (fun s _ => by simp [blockToks])
  simp only [instToks, List.length_append]; omega

lemma tagTwo_two (l : List Sym) : tagTwo (bits ((2 : Sym) :: l)) = true := rfl

lemma entCost_eq (I : Instance) (hI : I.Valid) (x : List Bool)
    (hc : cts (inner x) = (instToks I).map bits) (hcap : (cts (inner x)).length ≤ cap (inner x))
    (hd : dOf (inner x) = I.d) (hk : kOf (inner x) = I.k) (t : Fin I.τ)
    (e : (Fin I.d → ℤ) × (Fin I.k → ℚ) × ℕ) :
    entCost ((x, (t : ℕ)), (entT e).map bits) = (e.2.2 : ℚ) * ratEvalF I t e.1 := by
  unfold entCost
  show ((natOf (((entT e).map bits).getD (dOf (inner x) + kOf (inner x)) []) : ℕ) : ℚ) *
    polyAt ((inner x, (t : ℕ)), (((entT e).map bits).take (dOf (inner x))).map intQ) = _
  rw [hd, hk]
  have h1 : ((entT e).map bits).getD (I.d + I.k) [] = bits (sNat e.2.2) := by
    rw [List.getD_eq_getElem?_getD]
    simp [entT, intToks, vecToks]
  have h2 : (((entT e).map bits).take I.d).map intQ = List.ofFn fun i => (e.1 i : ℚ) := by
    simp only [entT, List.map_append, List.append_assoc]
    rw [List.take_left' (by simp [intToks])]
    simp [intToks, List.map_ofFn, Function.comp_def, intQ_bits]
  rw [h1, h2, natOf_bits, polyAt_eq I hI (inner x) hc hcap hd hk t e.1]

def fr (s : Sym) : List Sym := [(0 : Sym), s]

lemma total_eq (I : Instance) (hI : I.Valid) (y : Fin I.d → ℚ) (v : Fin I.k → ℚ) (cert : Cert I)
    (y' : Fin (homInstance I).d → ℚ) (v' : Fin (homInstance I).k → ℚ) (certH : Cert (homInstance I))
    (x : List Bool)
    (hin : inner x = bits ((encInstance I).flatMap fr ++ 1 :: encOutput (Output.optimal y v cert)))
    (hbb : bBits x = bits (encOutput (Output.optimal y' v' certH)))
    (hxlen : 2 * (encInstance I).length + 2 * (encOutput (Output.optimal y' v' certH)).length ≤ x.length) :
    total x = ratCertCost I certH := by
  -- instance side
  have hea : encOutput (Output.optimal y v cert) = 2 :: join (outToks I y v cert) := encOutput_optimal I y v cert
  have hu := unframe1 (encInstance I) 2 (join (outToks I y v cert))
  have hc : cts (inner x) = (instToks I).map bits := by
    unfold cts
    rw [hin, hea]
    show tokens (ctxBits (bits ((encInstance I).flatMap (fun s => [(0 : Sym), s]) ++ 1 :: 2 :: join (outToks I y v cert)))) = _
    rw [hu.1, encInstance_join]
    exact tokens_bits _ (No3.inst I)
  have hilen : (inner x).length = 2 * (2 * (encInstance I).length + 1 + (encOutput (Output.optimal y v cert)).length) := by
    rw [hin, bits_length, List.length_append]
    have : ((encInstance I).flatMap fr).length = 2 * (encInstance I).length := flatMap_frame_length _
    rw [this]; simp only [List.length_cons]; omega
  have htl : (instToks I).length ≤ (encInstance I).length := by
    rw [encInstance_join]; exact join_length_ge _
  have hol : (outToks I y v cert).length ≤ (encOutput (Output.optimal y v cert)).length := by
    rw [hea]; have := join_length_ge (outToks I y v cert); simp only [List.length_cons]; omega
  have hdk : I.d + I.k ≤ (outToks I y v cert).length := by simp [outToks, vecToks]
  have hcap : (cts (inner x)).length ≤ cap (inner x) := by
    rw [hc, List.length_map]; show _ ≤ (inner x).length; omega
  have hd : dOf (inner x) = I.d := by
    unfold dOf
    rw [hc, show ((instToks I).map bits).getD 0 [] = bits (sNat I.d) from rfl, natOf_bits]
    exact min_eq_right (by show _ ≤ (inner x).length; omega)
  have hk : kOf (inner x) = I.k := by
    unfold kOf
    rw [hc, show ((instToks I).map bits).getD 1 [] = bits (sNat I.k) from rfl, natOf_bits]
    exact min_eq_right (by show _ ≤ (inner x).length; omega)
  -- certificate side
  have heb : encOutput (Output.optimal y' v' certH) = 2 :: join (outToks (homInstance I) y' v' certH) :=
    encOutput_optimal (homInstance I) y' v' certH
  have hb : bts x = (outToks (homInstance I) y' v' certH).map bits := by
    unfold bts
    rw [hbb, heb]
    show tokens (bits (join (outToks (homInstance I) y' v' certH))) = _
    exact tokens_bits _ (No3.out (homInstance I) y' v' certH)
  have hobl : (outToks (homInstance I) y' v' certH).length ≤ (encOutput (Output.optimal y' v' certH)).length := by
    rw [heb]; have := join_length_ge (outToks (homInstance I) y' v' certH); simp only [List.length_cons]; omega
  have hcapb : (bts x).length ≤ cap x := by
    rw [hb, List.length_map]; show _ ≤ x.length; omega
  have hτ : tauOf x = I.τ := by
    unfold tauOf
    rw [hc, show ((instToks I).map bits).getD 2 [] = bits (sNat I.τ) from rfl, natOf_bits]
    have := tau_le_instToks I
    exact min_eq_right (by show _ ≤ x.length; omega)
  unfold total ratCertCost
  rw [hτ, sum_range_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold typeCost
  rw [cert_facts (homInstance I) x y' v' certH hb hcapb hd hk t, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact entCost_eq I hI x hc hcap hd hk t e

theorem spec (I : Instance) (hI : I.Valid) (a : Output I) (b : Output (homInstance I)) :
    resolveF (bits (((encInstance I).flatMap fr ++ 1 :: encOutput a).flatMap fr ++ 1 :: encOutput b)) =
      bits (encOutput (resolveOutput I a b)) := by
  obtain ⟨a0, ea, hea⟩ := encOutput_ne_nil a
  obtain ⟨b0, eb, heb⟩ := encOutput_ne_nil b
  set x := bits (((encInstance I).flatMap fr ++ 1 :: encOutput a).flatMap fr ++ 1 :: encOutput b) with hx
  have h1 := unframe1 ((encInstance I).flatMap fr ++ 1 :: encOutput a) b0 eb
  rw [← heb] at h1
  have hin : inner x = bits ((encInstance I).flatMap fr ++ 1 :: encOutput a) := h1.1
  have hbb : bBits x = bits (encOutput b) := h1.2
  have h2 := unframe1 (encInstance I) a0 ea
  rw [← hea] at h2
  have haB : aBits x = bits (encOutput a) := by
    unfold aBits; rw [hin]; exact h2.2
  have hxlen : 2 * (encInstance I).length + 2 * (encOutput b).length ≤ x.length := by
    rw [hx, bits_length, List.length_append]
    have h3 : (((encInstance I).flatMap fr ++ 1 :: encOutput a).flatMap fr).length =
        2 * ((encInstance I).flatMap fr ++ 1 :: encOutput a).length := flatMap_frame_length _
    have h4 : ((encInstance I).flatMap fr).length = 2 * (encInstance I).length := flatMap_frame_length _
    rw [h3, List.length_append, h4]; simp only [List.length_cons]; omega
  unfold resolveF
  rw [haB, hbb]
  cases a with
  | infeasible => rfl
  | unbounded => rfl
  | optimal y v cert =>
    rw [show tagTwo (bits (encOutput (Output.optimal y v cert))) = true by
      rw [encOutput_optimal]; rfl]
    simp only [if_true]
    cases b with
    | infeasible => rfl
    | unbounded => rfl
    | optimal y' v' certH =>
      rw [show tagTwo (bits (encOutput (Output.optimal y' v' certH))) = true by
        rw [encOutput_optimal]; rfl, total_eq I hI y v cert y' v' certH x hin hbb hxlen]
      show _ = bits (encOutput (if ratCertCost I certH < 0 then Output.unbounded else Output.optimal y v cert))
      by_cases hneg : ratCertCost I certH < 0
      · simp only [hneg, decide_true, Bool.and_self, if_true]; rfl
      · simp only [hneg, decide_false, Bool.and_false, Bool.false_eq_true, if_false]

theorem final (C0 : ℕ) (M : IntConeFPT.Machine)
    (hM : ∀ w out : List Sym, resolveF (bits w) = bits out →
      IntConeFPT.RunsWithin M w out (((w.length : ℝ) + 2) ^ C0)) :
    let frame := fun (x y : List Sym) => x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y
    ∀ I : Instance, I.Valid → ∀ (a : Output I) (b : Output (homInstance I)),
      let w := frame (frame (encInstance I) (encOutput a)) (encOutput b)
      IntConeFPT.RunsWithin M w (encOutput (resolveOutput I a b)) ((w.length + 2 : ℝ) ^ C0) := by
  intro frame I hI a b w
  exact hM w _ (spec I hI a b)

end RW

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace MergeW

section Generic

variable {α β : Type} [DecidableEq β]

def firstsBy (κ : α → β) (l : List α) : List α :=
  (l.zipIdx.filter fun p => decide ((l.map κ).idxOf (κ p.1) = p.2)).map Prod.fst

lemma firstsBy_snoc (κ : α → β) (l : List α) (a : α) :
    firstsBy κ (l ++ [a]) = firstsBy κ l ++ if κ a ∈ l.map κ then [] else [a] := by
  unfold firstsBy
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro p hp
    have hmem : κ p.1 ∈ l.map κ := List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hp)
    rw [List.map_append, List.idxOf_append_of_mem hmem]
  · simp only [List.zipIdx_cons, List.zipIdx_nil, zero_add, List.map_append, List.map_cons, List.map_nil]
    by_cases h : κ a ∈ l.map κ
    · have hlt : (l.map κ ++ [κ a]).idxOf (κ a) < l.length := by
        rw [List.idxOf_append_of_mem h]
        simpa using List.idxOf_lt_length_iff.mpr h
      simp [h, List.filter_cons, hlt.ne]
    · have : (l.map κ ++ [κ a]).idxOf (κ a) = l.length := by
        rw [List.idxOf_append_of_notMem h]; simp
      simp [h, List.filter_cons, this]

lemma firstsBy_nil (κ : α → β) : firstsBy κ ([] : List α) = [] := rfl

lemma firstsBy_props (κ : α → β) (l : List α) :
    ((firstsBy κ l).map κ).Nodup ∧ (∀ a ∈ firstsBy κ l, a ∈ l) ∧
      (∀ b, b ∈ (firstsBy κ l).map κ ↔ b ∈ l.map κ) := by
  induction l using List.reverseRecOn with
  | nil => simp [firstsBy_nil]
  | append_singleton l a ih =>
    obtain ⟨hn, hsub, hkeys⟩ := ih
    rw [firstsBy_snoc]
    by_cases h : κ a ∈ l.map κ
    · simp only [h, if_true, List.append_nil]
      refine ⟨hn, fun x hx => List.mem_append_left _ (hsub x hx), fun b => ?_⟩
      rw [hkeys b]
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (hb | rfl)
        · exact hb
        · exact h
    · simp only [h, if_false]
      refine ⟨?_, ?_, fun b => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro x hx y hy
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        intro hxy
        exact h ((hkeys x).mp hx |> fun hh => hxy ▸ hh)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (hsub x hx)
        · exact List.mem_append_right _ hx
      · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
        rw [hkeys b]

end Generic

section GenericMap

variable {α α' β β' : Type} [DecidableEq β] [DecidableEq β']

lemma firstsBy_map (κ : α → β) (κ' : α' → β') (f : α → α') (g : β → β') (hg : Function.Injective g)
    (hfg : ∀ a, κ' (f a) = g (κ a)) (l : List α) :
    firstsBy κ' (l.map f) = (firstsBy κ l).map f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.map_cons, List.map_nil, firstsBy_snoc, firstsBy_snoc, ih, List.map_append]
    congr 1
    have hiff : κ' (f a) ∈ (l.map f).map κ' ↔ κ a ∈ l.map κ := by
      simp only [List.mem_map, hfg]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
        exact ⟨b, hb, hg (by rw [← hfg, h])⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨f b, ⟨b, hb, rfl⟩, by rw [hfg, h]⟩
    by_cases h : κ a ∈ l.map κ
    · rw [if_pos h, if_pos (hiff.mpr h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]; rfl

end GenericMap

end MergeW

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace R6
open MergeW PE RW

abbrev Ent := List ℚ × List ℚ × ℚ
abbrev encEnt : Ent ↪ List Bool := encPair (encList encRat) (encPair (encList encRat) encRat)
abbrev Par := (ℕ × ℕ × ℕ × ℕ) × (List ℚ × List ℚ × ℚ)
abbrev encPar : Par ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair (encList encRat) (encPair (encList encRat) encRat))
abbrev Ctx := Par × List Ent
abbrev encCtx : Ctx ↪ List Bool := encPair encPar (encList encEnt)
abbrev encCN : Ctx × ℕ ↪ List Bool := encPair encCtx encUnary
abbrev encCNN : (Ctx × ℕ) × ℕ ↪ List Bool := encPair encCN encUnary

def qf (θ : ℚ) : ℚ := ((⌊θ⌋.toNat : ℕ) : ℚ)
def df (θ : ℚ) : ℚ := θ - qf θ
def PQ (c : Ctx) : ℚ := ((c.1.1.1 : ℕ) : ℚ)

@[fun_prop]
theorem qf_pt : ComputableInPolyTime qf encRat encRat := by
  unfold qf
  exact ComputableInPolyTime.rat_natCast'
    (ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.rat_floor)

@[fun_prop]
theorem df_pt : ComputableInPolyTime df encRat encRat := by
  unfold df
  exact ComputableInPolyTime.rat_sub' ComputableInPolyTime.id' qf_pt

@[fun_prop]
theorem PQ_pt : ComputableInPolyTime PQ encCtx encRat := by
  unfold PQ
  exact ComputableInPolyTime.rat_natCast'
    (ComputableTidilyInPolyTime.unary_to_binary.computableInPolyTime.comp
      (by fun_prop : ComputableInPolyTime (fun c : Ctx => c.1.1.1) encCtx encUnary))

theorem lift {γ β : Type} {encG : γ ↪ List Bool} {encB : β ↪ List Bool} {f : Ctx → β} {g : γ → Ctx}
    (hf : ComputableInPolyTime f encCtx encB) (hg : ComputableInPolyTime g encG encCtx) :
    ComputableInPolyTime (fun a => f (g a)) encG encB := hf.comp hg

def rhoU (p : Ctx × ℚ) : ℕ := min p.1.1.1.2.2.2 (⌊PQ p.1 * df p.2⌋.toNat)

@[fun_prop]
theorem rhoU_pt : ComputableInPolyTime rhoU (encPair encCtx encRat) encUnary := by
  unfold rhoU
  have h1 : ComputableInPolyTime (fun p : Ctx × ℚ => PQ p.1 * df p.2) (encPair encCtx encRat) encRat :=
    ComputableInPolyTime.rat_mul' (PQ_pt.comp (g := fun p : Ctx × ℚ => p.1) (by fun_prop))
      (df_pt.comp (g := fun p : Ctx × ℚ => p.2) (by fun_prop))
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop)
    (ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_floor' h1))

def ellQ (c : Ctx) : ℚ := max (c.1.2.2.2 - (c.2.map fun e => qf e.2.2).sum) 0
def ellU (c : Ctx) : ℕ := min c.1.1.2.2.2 (⌊ellQ c⌋.toNat)

@[fun_prop]
theorem ellQ_pt : ComputableInPolyTime ellQ encCtx encRat := by
  unfold ellQ
  have hq : ComputableInPolyTime (fun e : Ent => qf e.2.2) encEnt encRat :=
    qf_pt.comp (g := fun e : Ent => e.2.2) (by fun_prop)
  have hs : ComputableInPolyTime (fun c : Ctx => (c.2.map fun e => qf e.2.2).sum) encCtx encRat :=
    ComputableInPolyTime.rat_sum' ((ComputableTidilyInPolyTime.map hq.tidy).comp
      (by fun_prop : ComputableInPolyTime (fun c : Ctx => c.2) encCtx (encList encEnt)).tidy).computableInPolyTime
  exact ComputableInPolyTime.rat_max'
    (ComputableInPolyTime.rat_sub' (by fun_prop : ComputableInPolyTime (fun c : Ctx => c.1.2.2.2) encCtx encRat) hs)
    (ComputableInPolyTime.const 0)

@[fun_prop]
theorem ellU_pt : ComputableInPolyTime ellU encCtx encUnary := by
  unfold ellU
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop)
    (ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_floor' ellQ_pt))

def pool (c : Ctx) : List ℕ := (c.2.zipIdx).flatMap fun ei => List.replicate (rhoU (c, ei.1.2.2)) ei.2
def used (c : Ctx) : List ℕ := (pool c).take (c.1.1.1 * (ellU c - 1))
def chunkAt (p : Ctx × ℕ) : List ℕ := ((used p.1).drop (p.2 * p.1.1.1.1)).take p.1.1.1.1
def entAt (p : Ctx × ℕ) : Ent := p.1.2.getD p.2 ([], [], 0)

@[fun_prop]
theorem pool_pt : ComputableInPolyTime pool encCtx (encList encUnary) := by
  unfold pool
  have hz : ComputableInPolyTime (fun c : Ctx => c.2.zipIdx) encCtx (encList (encPair encEnt encUnary)) :=
    (ComputableTidilyInPolyTime.zipIdx encEnt).computableInPolyTime.comp (g := fun c : Ctx => c.2) (by fun_prop)
  have hf : ComputableInPolyTime (fun q : Ctx × (Ent × ℕ) => List.replicate (rhoU (q.1, q.2.1.2.2)) q.2.2)
      (encPair encCtx (encPair encEnt encUnary)) (encList encUnary) :=
    ComputableInPolyTime.replicate
      (rhoU_pt.comp (g := fun q : Ctx × (Ent × ℕ) => (q.1, q.2.1.2.2)) (by fun_prop)) (by fun_prop)
  exact (ComputableTidilyInPolyTime.flatMapWithInput
    (f := fun (c : Ctx) (ei : Ent × ℕ) => List.replicate (rhoU (c, ei.1.2.2)) ei.2) hz.tidy hf.tidy).computableInPolyTime

@[fun_prop]
theorem used_pt : ComputableInPolyTime used encCtx (encList encUnary) := by
  unfold used
  have h1 : ComputableInPolyTime (fun c : Ctx => c.1.1.1 * (ellU c - 1)) encCtx encUnary := by
    have := ellU_pt
    fun_prop
  exact (ComputableTidilyInPolyTime.listTakeWithInput pool_pt.tidy h1.tidy).computableInPolyTime

@[fun_prop]
theorem chunkAt_pt : ComputableInPolyTime chunkAt encCN (encList encUnary) := by
  unfold chunkAt
  have hu : ComputableInPolyTime (fun p : Ctx × ℕ => used p.1) encCN (encList encUnary) :=
    used_pt.comp (g := fun p : Ctx × ℕ => p.1) (by fun_prop)
  have h1 : ComputableInPolyTime (fun p : Ctx × ℕ => p.2 * p.1.1.1.1) encCN encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.1.1.1) encCN encUnary := by fun_prop
  exact (ComputableTidilyInPolyTime.listTakeWithInput
    (ComputableTidilyInPolyTime.listDropWithInput hu.tidy h1.tidy) h2.tidy).computableInPolyTime

@[fun_prop]
theorem entAt_pt : ComputableInPolyTime entAt encCN encEnt := by
  unfold entAt
  exact ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.2) encCN (encList encEnt))
    (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.2) encCN encUnary) ([], [], 0)

def rAt (q : (Ctx × ℕ) × ℕ) : ℚ := q.1.1.1.2.1.getD q.2 0

def xTerm (q : (Ctx × ℕ) × ℕ) : ℚ :=
  rAt q + ((chunkAt q.1).map fun idx =>
    ((⌊((entAt (q.1.1, idx)).1.getD q.2 0 - rAt q) / PQ q.1.1⌋ : ℤ) : ℚ)).sum

def xAvgAt (p : Ctx × ℕ) : List ℚ := (List.range p.1.1.1.2.1).map fun i => xTerm (p, i)

def uTerm (q : (Ctx × ℕ) × ℕ) : ℚ :=
  ((chunkAt q.1).map fun idx => (entAt (q.1.1, idx)).2.1.getD q.2 0).sum / PQ q.1.1

def uAvgAt (p : Ctx × ℕ) : List ℚ := (List.range p.1.1.1.2.2.1).map fun i => uTerm (p, i)

@[fun_prop]
theorem rAt_pt : ComputableInPolyTime rAt encCNN encRat := by
  unfold rAt
  exact ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.1.1.1.2.1) encCNN (encList encRat))
    (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.2) encCNN encUnary) 0

theorem entAt3_pt : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => entAt (r.1.1.1, r.2))
    (encPair encCNN encUnary) encEnt :=
  entAt_pt.comp (g := fun r : ((Ctx × ℕ) × ℕ) × ℕ => (r.1.1.1, r.2)) (by fun_prop)

@[fun_prop]
theorem xTerm_pt : ComputableInPolyTime xTerm encCNN encRat := by
  unfold xTerm
  have hch : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => chunkAt q.1) encCNN (encList encUnary) :=
    chunkAt_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => q.1) (by fun_prop)
  have hf : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ =>
      ((⌊((entAt (r.1.1.1, r.2)).1.getD r.1.2 0 - rAt r.1) / PQ r.1.1.1⌋ : ℤ) : ℚ))
      (encPair encCNN encUnary) encRat := by
    have hx : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (entAt (r.1.1.1, r.2)).1.getD r.1.2 0)
        (encPair encCNN encUnary) encRat :=
      ComputableInPolyTime.listGetDWithInput
        (by have := entAt3_pt; fun_prop : ComputableInPolyTime
          (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (entAt (r.1.1.1, r.2)).1) (encPair encCNN encUnary) (encList encRat))
        (by fun_prop : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.2) (encPair encCNN encUnary) encUnary) 0
    have hr : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => rAt r.1) (encPair encCNN encUnary) encRat :=
      rAt_pt.comp (g := fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1) (by fun_prop)
    have hP : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => PQ r.1.1.1) (encPair encCNN encUnary) encRat :=
      PQ_pt.comp (g := fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.1.1) (by fun_prop)
    exact ComputableInPolyTime.rat_intCast' (ComputableInPolyTime.rat_floor'
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' hx hr) hP))
  have hs := ComputableInPolyTime.rat_sum' (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (q : (Ctx × ℕ) × ℕ) idx =>
      ((⌊((entAt (q.1.1, idx)).1.getD q.2 0 - rAt q) / PQ q.1.1⌋ : ℤ) : ℚ)) hch.tidy hf.tidy).computableInPolyTime
  exact ComputableInPolyTime.rat_add' rAt_pt hs

@[fun_prop]
theorem xAvgAt_pt : ComputableInPolyTime xAvgAt encCN (encList encRat) := by
  unfold xAvgAt
  have hr : ComputableInPolyTime (fun p : Ctx × ℕ => List.range p.1.1.1.2.1) encCN (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun p : Ctx × ℕ => p.1.1.1.2.1) (by fun_prop)
  exact (ComputableTidilyInPolyTime.mapWithInput (f := fun (p : Ctx × ℕ) i => xTerm (p, i))
    hr.tidy xTerm_pt.tidy).computableInPolyTime

@[fun_prop]
theorem uTerm_pt : ComputableInPolyTime uTerm encCNN encRat := by
  unfold uTerm
  have hch : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => chunkAt q.1) encCNN (encList encUnary) :=
    chunkAt_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => q.1) (by fun_prop)
  have hf : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (entAt (r.1.1.1, r.2)).2.1.getD r.1.2 0)
      (encPair encCNN encUnary) encRat :=
    ComputableInPolyTime.listGetDWithInput
      (by have := entAt3_pt; fun_prop : ComputableInPolyTime
        (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (entAt (r.1.1.1, r.2)).2.1) (encPair encCNN encUnary) (encList encRat))
      (by fun_prop : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.2) (encPair encCNN encUnary) encUnary) 0
  have hs := ComputableInPolyTime.rat_sum' (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (q : (Ctx × ℕ) × ℕ) idx => (entAt (q.1.1, idx)).2.1.getD q.2 0) hch.tidy hf.tidy).computableInPolyTime
  exact ComputableInPolyTime.rat_div' hs (PQ_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => q.1.1) (by fun_prop))

@[fun_prop]
theorem uAvgAt_pt : ComputableInPolyTime uAvgAt encCN (encList encRat) := by
  unfold uAvgAt
  have hr : ComputableInPolyTime (fun p : Ctx × ℕ => List.range p.1.1.1.2.2.1) encCN (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun p : Ctx × ℕ => p.1.1.1.2.2.1) (by fun_prop)
  exact (ComputableTidilyInPolyTime.mapWithInput (f := fun (p : Ctx × ℕ) i => uTerm (p, i))
    hr.tidy uTerm_pt.tidy).computableInPolyTime

def betaAt (p : Ctx × ℕ) : ℚ := df (entAt p).2.2 - (((used p.1).count p.2 : ℕ) : ℚ) / PQ p.1

@[fun_prop]
theorem betaAt_pt : ComputableInPolyTime betaAt encCN encRat := by
  unfold betaAt
  have h1 : ComputableInPolyTime (fun p : Ctx × ℕ => df (entAt p).2.2) encCN encRat :=
    df_pt.comp (g := fun p : Ctx × ℕ => (entAt p).2.2) (by have := entAt_pt; fun_prop)
  have hu : ComputableInPolyTime (fun p : Ctx × ℕ => used p.1) encCN (encList encUnary) :=
    used_pt.comp (g := fun p : Ctx × ℕ => p.1) (by fun_prop)
  have hc : ComputableInPolyTime (fun p : Ctx × ℕ => (used p.1).count p.2) encCN encUnary :=
    (ComputableTidilyInPolyTime.countWithInput hu.tidy
      (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.2) encCN encUnary).tidy).computableInPolyTime
  have hcq : ComputableInPolyTime (fun p : Ctx × ℕ => (((used p.1).count p.2 : ℕ) : ℚ)) encCN encRat :=
    ComputableInPolyTime.rat_natCast' (ComputableTidilyInPolyTime.unary_to_binary.computableInPolyTime.comp hc)
  exact ComputableInPolyTime.rat_sub' h1
    (ComputableInPolyTime.rat_div' hcq (PQ_pt.comp (g := fun p : Ctx × ℕ => p.1) (by fun_prop)))

def xFin (p : Ctx × ℕ) : ℚ :=
  p.1.1.2.2.1.getD p.2 0 - (p.1.2.map fun e => qf e.2.2 * e.1.getD p.2 0).sum -
    ((List.range (ellU p.1 - 1)).map fun j => xTerm ((p.1, j), p.2)).sum

def uFin (p : Ctx × ℕ) : ℚ :=
  ((List.range p.1.2.length).map fun idx => betaAt (p.1, idx) * (entAt (p.1, idx)).2.1.getD p.2 0).sum

@[fun_prop]
theorem xFin_pt : ComputableInPolyTime xFin encCN encRat := by
  unfold xFin
  have hi : ComputableInPolyTime (fun p : Ctx × ℕ => p.2) encCN encUnary := by fun_prop
  have h1 : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.1.2.2.1.getD p.2 0) encCN encRat :=
    ComputableInPolyTime.listGetDWithInput
      (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.1.2.2.1) encCN (encList encRat)) hi 0
  have hf2 : ComputableInPolyTime (fun q : (Ctx × ℕ) × Ent => qf q.2.2.2 * q.2.1.getD q.1.2 0)
      (encPair encCN encEnt) encRat :=
    ComputableInPolyTime.rat_mul' (qf_pt.comp (g := fun q : (Ctx × ℕ) × Ent => q.2.2.2) (by fun_prop))
      (ComputableInPolyTime.listGetDWithInput
        (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × Ent => q.2.1) (encPair encCN encEnt) (encList encRat))
        (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × Ent => q.1.2) (encPair encCN encEnt) encUnary) 0)
  have h2 := ComputableInPolyTime.rat_sum' (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (p : Ctx × ℕ) (e : Ent) => qf e.2.2 * e.1.getD p.2 0)
    (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.2) encCN (encList encEnt)).tidy hf2.tidy).computableInPolyTime
  have hr : ComputableInPolyTime (fun p : Ctx × ℕ => List.range (ellU p.1 - 1)) encCN (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun p : Ctx × ℕ => ellU p.1 - 1)
      (by
        have hell : ComputableInPolyTime (fun p : Ctx × ℕ => ellU p.1) encCN encUnary :=
          ellU_pt.comp (g := fun p : Ctx × ℕ => p.1)
            (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.1) encCN encCtx)
        fun_prop)
  have hf3 : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => xTerm ((q.1.1, q.2), q.1.2)) encCNN encRat :=
    xTerm_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => ((q.1.1, q.2), q.1.2)) (by fun_prop)
  have h3 := ComputableInPolyTime.rat_sum' (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (p : Ctx × ℕ) j => xTerm ((p.1, j), p.2)) hr.tidy hf3.tidy).computableInPolyTime
  exact ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_sub' h1 h2) h3

@[fun_prop]
theorem uFin_pt : ComputableInPolyTime uFin encCN encRat := by
  unfold uFin
  have hr : ComputableInPolyTime (fun p : Ctx × ℕ => List.range p.1.2.length) encCN (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun p : Ctx × ℕ => p.1.2.length)
      ((ComputableTidilyInPolyTime.length_list encEnt).computableInPolyTime.comp
        (by fun_prop : ComputableInPolyTime (fun p : Ctx × ℕ => p.1.2) encCN (encList encEnt)))
  have hf : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => betaAt (q.1.1, q.2) * (entAt (q.1.1, q.2)).2.1.getD q.1.2 0)
      encCNN encRat := by
    have he : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => entAt (q.1.1, q.2)) encCNN encEnt :=
      entAt_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
    exact ComputableInPolyTime.rat_mul' (betaAt_pt.comp (g := fun q : (Ctx × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (ComputableInPolyTime.listGetDWithInput
        (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => (entAt (q.1.1, q.2)).2.1) encCNN (encList encRat))
        (by fun_prop : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.1.2) encCNN encUnary) 0)
  exact ComputableInPolyTime.rat_sum' (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (p : Ctx × ℕ) idx => betaAt (p.1, idx) * (entAt (p.1, idx)).2.1.getD p.2 0) hr.tidy hf.tidy).computableInPolyTime

end R6

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace R6
open MergeW PE RW

def toOut (e : Ent) : Ent := (e.1, e.2.1, qf e.2.2)

@[fun_prop]
theorem toOut_pt : ComputableInPolyTime toOut encEnt encEnt := by
  unfold toOut
  have h3 : ComputableInPolyTime (fun e : Ent => qf e.2.2) encEnt encRat :=
    qf_pt.comp (g := fun e : Ent => e.2.2) (by fun_prop)
  exact ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop) h3)

def avgEnt (p : Ctx × ℕ) : Ent := (xAvgAt p, uAvgAt p, 1)

@[fun_prop]
theorem avgEnt_pt : ComputableInPolyTime avgEnt encCN encEnt := by
  unfold avgEnt
  exact ComputableInPolyTime.prod xAvgAt_pt (ComputableInPolyTime.prod uAvgAt_pt (ComputableInPolyTime.const 1))

def finEnt (c : Ctx) : Ent :=
  ((List.range c.1.1.2.1).map fun i => xFin (c, i), (List.range c.1.1.2.2.1).map fun i => uFin (c, i), 1)

@[fun_prop]
theorem finEnt_pt : ComputableInPolyTime finEnt encCtx encEnt := by
  unfold finEnt
  have hr1 : ComputableInPolyTime (fun c : Ctx => List.range c.1.1.2.1) encCtx (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun c : Ctx => c.1.1.2.1) (by fun_prop)
  have hr2 : ComputableInPolyTime (fun c : Ctx => List.range c.1.1.2.2.1) encCtx (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun c : Ctx => c.1.1.2.2.1) (by fun_prop)
  have h1 := (ComputableTidilyInPolyTime.mapWithInput (f := fun (c : Ctx) i => xFin (c, i))
    hr1.tidy xFin_pt.tidy).computableInPolyTime
  have h2 := (ComputableTidilyInPolyTime.mapWithInput (f := fun (c : Ctx) i => uFin (c, i))
    hr2.tidy uFin_pt.tidy).computableInPolyTime
  exact ComputableInPolyTime.prod h1 (ComputableInPolyTime.prod h2 (ComputableInPolyTime.const 1))

def rawOf (c : Ctx) : List Ent :=
  if decide (ellQ c ≤ 0) then c.2.map toOut
  else ((c.2.filter fun e => decide (0 < qf e.2.2)).map toOut) ++
    (((List.range (ellU c - 1)).map fun j => avgEnt (c, j)) ++ [finEnt c])

@[fun_prop]
theorem rawOf_pt : ComputableInPolyTime rawOf encCtx (encList encEnt) := by
  unfold rawOf
  have hE : ComputableInPolyTime (fun c : Ctx => c.2) encCtx (encList encEnt) := by fun_prop
  have hA : ComputableTidilyInPolyTime (fun c : Ctx => c.2.map toOut) encCtx (encList encEnt) :=
    (ComputableTidilyInPolyTime.map toOut_pt.tidy).comp hE.tidy
  have htest : ComputableInPolyTime (fun e : Ent => decide (0 < qf e.2.2)) encEnt encBool :=
    ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0)
      (qf_pt.comp (g := fun e : Ent => e.2.2) (by fun_prop))
  have hB : ComputableTidilyInPolyTime (fun c : Ctx => (c.2.filter fun e => decide (0 < qf e.2.2)).map toOut)
      encCtx (encList encEnt) :=
    (ComputableTidilyInPolyTime.map toOut_pt.tidy).comp
      ((ComputableTidilyInPolyTime.filter htest.tidy).comp hE.tidy)
  have hr : ComputableInPolyTime (fun c : Ctx => List.range (ellU c - 1)) encCtx (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp (g := fun c : Ctx => ellU c - 1)
      (by have := ellU_pt; fun_prop)
  have hC : ComputableTidilyInPolyTime (fun c : Ctx => (List.range (ellU c - 1)).map fun j => avgEnt (c, j))
      encCtx (encList encEnt) :=
    ComputableTidilyInPolyTime.mapWithInput (f := fun (c : Ctx) j => avgEnt (c, j)) hr.tidy avgEnt_pt.tidy
  have hD : ComputableTidilyInPolyTime (fun c : Ctx => [finEnt c]) encCtx (encList encEnt) :=
    ComputableTidilyInPolyTime.cons' finEnt_pt.tidy (ComputableInPolyTime.const []).tidy
  have hcond : ComputableInPolyTime (fun c : Ctx => decide (ellQ c ≤ 0)) encCtx encBool :=
    ComputableInPolyTime.rat_le' ellQ_pt (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite' hcond hA.computableInPolyTime
    (ComputableTidilyInPolyTime.listAppend' hB (ComputableTidilyInPolyTime.listAppend' hC hD)).computableInPolyTime

abbrev Key := List ℚ × List ℚ
abbrev encKey : Key ↪ List Bool := encPair (encList encRat) (encList encRat)

def keyE (e : Ent) : Key := (e.1, e.2.1)

@[fun_prop]
theorem keyE_pt : ComputableInPolyTime keyE encEnt encKey := by
  unfold keyE
  fun_prop

def multOf (p : List Ent × Ent) : ℚ :=
  ((p.1.filter fun h => decide (keyE h = keyE p.2)).map fun h => h.2.2).sum

def dedupe (l : List Ent) : List Ent :=
  ((firstsBy keyE l.reverse).reverse).map fun e => (e.1, e.2.1, multOf (l, e))

@[fun_prop]
theorem multOf_pt : ComputableInPolyTime multOf (encPair (encList encEnt) encEnt) encRat := by
  unfold multOf
  have htest : ComputableInPolyTime (fun q : (List Ent × Ent) × Ent => decide (keyE q.2 = keyE q.1.2))
      (encPair (encPair (encList encEnt) encEnt) encEnt) encBool :=
    (ComputableTidilyInPolyTime.decide_eq'
      (keyE_pt.comp (g := fun q : (List Ent × Ent) × Ent => q.2) (by fun_prop)).tidy
      (keyE_pt.comp (g := fun q : (List Ent × Ent) × Ent => q.1.2) (by fun_prop)).tidy).computableInPolyTime
  have hfil := ComputableTidilyInPolyTime.filterWithInput
    (test := fun (p : List Ent × Ent) (h : Ent) => decide (keyE h = keyE p.2))
    (by fun_prop : ComputableInPolyTime (fun p : List Ent × Ent => p.1) (encPair (encList encEnt) encEnt)
      (encList encEnt)).tidy htest.tidy
  have hm : ComputableInPolyTime (fun h : Ent => h.2.2) encEnt encRat := by fun_prop
  exact ComputableInPolyTime.rat_sum' ((ComputableTidilyInPolyTime.map hm.tidy).comp hfil).computableInPolyTime

@[fun_prop]
theorem dedupe_pt : ComputableInPolyTime dedupe (encList encEnt) (encList encEnt) := by
  unfold dedupe firstsBy
  have hrev : ComputableInPolyTime (fun l : List Ent => l.reverse) (encList encEnt) (encList encEnt) :=
    (ComputableTidilyInPolyTime.listReverse encEnt).computableInPolyTime
  have hz : ComputableInPolyTime (fun l : List Ent => l.reverse.zipIdx) (encList encEnt)
      (encList (encPair encEnt encUnary)) :=
    (ComputableTidilyInPolyTime.zipIdx encEnt).computableInPolyTime.comp hrev
  have hkeys : ComputableInPolyTime (fun q : List Ent × (Ent × ℕ) => q.1.reverse.map keyE)
      (encPair (encList encEnt) (encPair encEnt encUnary)) (encList encKey) :=
    ((ComputableTidilyInPolyTime.map keyE_pt.tidy).comp
      (hrev.comp (g := fun q : List Ent × (Ent × ℕ) => q.1) (by fun_prop)).tidy).computableInPolyTime
  have hidx := (ComputableTidilyInPolyTime.idxOfWithInput hkeys.tidy
    (keyE_pt.comp (g := fun q : List Ent × (Ent × ℕ) => q.2.1) (by fun_prop)).tidy).computableInPolyTime
  have htest : ComputableInPolyTime (fun q : List Ent × (Ent × ℕ) =>
      decide (@List.idxOf Key instBEqOfDecidableEq (keyE q.2.1) (q.1.reverse.map keyE) = q.2.2))
      (encPair (encList encEnt) (encPair encEnt encUnary)) encBool :=
    (ComputableTidilyInPolyTime.decide_eq' hidx.tidy
      (by fun_prop : ComputableInPolyTime (fun q : List Ent × (Ent × ℕ) => q.2.2)
        (encPair (encList encEnt) (encPair encEnt encUnary)) encUnary).tidy).computableInPolyTime
  have hfil := ComputableTidilyInPolyTime.filterWithInput
    (test := fun (l : List Ent) (p : Ent × ℕ) => decide (@List.idxOf Key instBEqOfDecidableEq (keyE p.1) (l.reverse.map keyE) = p.2))
    hz.tidy htest.tidy
  have hfst := (ComputableTidilyInPolyTime.map (f := Prod.fst)
    (by fun_prop : ComputableInPolyTime (Prod.fst : Ent × ℕ → Ent) (encPair encEnt encUnary) encEnt).tidy).comp hfil
  have hr2 := (ComputableTidilyInPolyTime.listReverse encEnt).comp hfst
  have hf : ComputableInPolyTime (fun q : List Ent × Ent => ((q.2.1, q.2.2.1, multOf (q.1, q.2)) : Ent))
      (encPair (encList encEnt) encEnt) encEnt :=
    ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop) multOf_pt)
  exact (ComputableTidilyInPolyTime.mapWithInput (f := fun (l : List Ent) (e : Ent) =>
    ((e.1, e.2.1, multOf (l, e)) : Ent)) hr2 hf.tidy).computableInPolyTime

def coreOut (c : Ctx) : List Ent := dedupe (rawOf c)

@[fun_prop]
theorem coreOut_pt : ComputableInPolyTime coreOut encCtx (encList encEnt) := dedupe_pt.comp rawOf_pt

def intTokQ (v : ℚ) : List Bool := [false, decide (v.num < 0)] ++ natTok v.num.natAbs
def natTokQ (v : ℚ) : List Bool := natTok v.num.natAbs
def entToksB (e : Ent) : Toks := e.1.map intTokQ ++ (e.2.1.map ratTok ++ [natTokQ e.2.2])
def certBits (l : List Ent) : List Bool := serialize (natTok l.length :: l.flatMap entToksB)

@[fun_prop]
theorem natTokQ_pt : ComputableInPolyTime natTokQ encRat encBits :=
  natTok_pt.comp (ComputableTidilyInPolyTime.intBin_natAbs.computableInPolyTime.comp ComputableInPolyTime.rat_num)

@[fun_prop]
theorem intTokQ_pt : ComputableInPolyTime intTokQ encRat encBits := by
  unfold intTokQ
  have h1 : ComputableInPolyTime (fun q : ℚ => [false, decide (q.num < 0)]) encRat encBits := by
    have : ComputableInPolyTime (fun q : ℚ => decide (q.num < 0)) encRat encBool :=
      ComputableTidilyInPolyTime.intBin_isNeg.computableInPolyTime.comp ComputableInPolyTime.rat_num
    fun_prop
  exact (ComputableTidilyInPolyTime.bitsAppend h1.tidy natTokQ_pt.tidy).computableInPolyTime

@[fun_prop]
theorem entToksB_pt : ComputableInPolyTime entToksB encEnt (encList encBits) := by
  unfold entToksB
  have h1 : ComputableTidilyInPolyTime (fun e : Ent => e.1.map intTokQ) encEnt (encList encBits) :=
    (ComputableTidilyInPolyTime.map intTokQ_pt.tidy).comp
      (by fun_prop : ComputableInPolyTime (fun e : Ent => e.1) encEnt (encList encRat)).tidy
  have h2 : ComputableTidilyInPolyTime (fun e : Ent => e.2.1.map ratTok) encEnt (encList encBits) :=
    (ComputableTidilyInPolyTime.map ratTok_pt.tidy).comp
      (by fun_prop : ComputableInPolyTime (fun e : Ent => e.2.1) encEnt (encList encRat)).tidy
  have h3 : ComputableTidilyInPolyTime (fun e : Ent => [natTokQ e.2.2]) encEnt (encList encBits) :=
    ComputableTidilyInPolyTime.cons' (natTokQ_pt.comp (g := fun e : Ent => e.2.2) (by fun_prop)).tidy
      (ComputableInPolyTime.const []).tidy
  exact (ComputableTidilyInPolyTime.listAppend' h1 (ComputableTidilyInPolyTime.listAppend' h2 h3)).computableInPolyTime

@[fun_prop]
theorem certBits_pt : ComputableInPolyTime certBits (encList encEnt) encBits := by
  unfold certBits
  have hlen : ComputableInPolyTime (fun l : List Ent => natTok l.length) (encList encEnt) encBits :=
    natTok_pt.comp (ComputableInPolyTime.length_list_binary encEnt)
  have hfm : ComputableTidilyInPolyTime (fun l : List Ent => l.flatMap entToksB) (encList encEnt) (encList encBits) :=
    (ComputableTidilyInPolyTime.flatten encBits).comp
      ((ComputableTidilyInPolyTime.map entToksB_pt.tidy))
  exact serialize_pt.comp (ComputableTidilyInPolyTime.cons' hlen.tidy hfm).computableInPolyTime

end R6

open Turing Turing.MultiTapeTM
open Encoding (encRat)

namespace R6
open MergeW PE RW

def oneIdx (x : List Bool) : ℕ := @List.idxOf _ instBEqOfDecidableEq [false, true] (rows x)
def restB (x : List Bool) : List Bool := x.drop (2 * oneIdx x + 2)
def cTs (x : List Bool) : Toks := tokens (ctxBits (restB x))
def oTs (x : List Bool) : Toks := tokens (payAfter (restB x))
def pD (x : List Bool) : ℕ := min x.length (natOf ((cTs x).getD 0 []))
def pK (x : List Bool) : ℕ := min x.length (natOf ((cTs x).getD 1 []))
def natQ (t : List Bool) : ℚ := ((natOf t : ℕ) : ℚ)
def pR (x : List Bool) : List ℚ := (((cTs x).drop 2).take (pD x)).map natQ
def pZ (x : List Bool) : List ℚ := (((cTs x).drop (2 + pD x)).take (pD x)).map intQ
def pN (x : List Bool) : ℚ := natQ ((cTs x).getD (2 + pD x + pD x) [])
def pLen (x : List Bool) : ℕ := min x.length (natOf ((oTs x).getD (2 + pD x + pK x) []))
def entTok (p : List Bool × ℕ) : Toks :=
  (((oTs p.1).drop (3 + pD p.1 + pK p.1)).drop (p.2 * (pD p.1 + pK p.1 + 1))).take (pD p.1 + pK p.1 + 1)
def entOf (p : List Bool × ℕ) : Ent :=
  (((entTok p).take (pD p.1)).map intQ, (((entTok p).drop (pD p.1)).take (pK p.1)).map ratOf,
    ratOf ((entTok p).getD (pD p.1 + pK p.1) []))
def pE (x : List Bool) : List Ent := (List.range (pLen x)).map fun i => entOf (x, i)
def parse (x : List Bool) : Ctx := (((oneIdx x, pD x, pK x, x.length), (pR x, pZ x, pN x)), pE x)
def coreParse : List Bool → List Ent := coreOut ∘ parse
def roundF : List Bool → List Bool := certBits ∘ coreParse

abbrev encXN : List Bool × ℕ ↪ List Bool := encPair encBits encUnary

@[fun_prop]
theorem oneIdx_pt : ComputableInPolyTime oneIdx encBits encUnary := by
  unfold oneIdx
  exact (ComputableTidilyInPolyTime.idxOfWithInput rows_pt.tidy (ComputableInPolyTime.const _).tidy).computableInPolyTime

@[fun_prop]
theorem restB_pt : ComputableInPolyTime restB encBits encBits := by
  unfold restB
  exact (ComputableTidilyInPolyTime.bitsDropWithInput (ComputableInPolyTime.id').tidy
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => 2 * oneIdx x + 2) encBits encUnary).tidy).computableInPolyTime

@[fun_prop]
theorem cTs_pt : ComputableInPolyTime cTs encBits (encList encBits) := tokens_pt.comp (ctxBits_pt.comp restB_pt)

@[fun_prop]
theorem oTs_pt : ComputableInPolyTime oTs encBits (encList encBits) := tokens_pt.comp (payAfter_pt.comp restB_pt)

theorem len_pt : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := cap_pt

@[fun_prop]
theorem pD_pt : ComputableInPolyTime pD encBits encUnary :=
  capNat_pt len_pt (getD_pt cTs_pt (ComputableInPolyTime.const 0))

@[fun_prop]
theorem pK_pt : ComputableInPolyTime pK encBits encUnary :=
  capNat_pt len_pt (getD_pt cTs_pt (ComputableInPolyTime.const 1))

@[fun_prop]
theorem natQ_pt : ComputableInPolyTime natQ encBits encRat := by
  unfold natQ
  exact ComputableInPolyTime.rat_natCast' natOf_pt

@[fun_prop]
theorem pR_pt : ComputableInPolyTime pR encBits (encList encRat) := by
  unfold pR
  have h := ComputableTidilyInPolyTime.listTakeWithInput
    (ComputableTidilyInPolyTime.listDropWithInput cTs_pt.tidy (ComputableInPolyTime.const 2).tidy) pD_pt.tidy
  exact ((ComputableTidilyInPolyTime.map natQ_pt.tidy).comp h).computableInPolyTime

@[fun_prop]
theorem pZ_pt : ComputableInPolyTime pZ encBits (encList encRat) := by
  unfold pZ
  have h := ComputableTidilyInPolyTime.listTakeWithInput
    (ComputableTidilyInPolyTime.listDropWithInput cTs_pt.tidy
      (by fun_prop : ComputableInPolyTime (fun x : List Bool => 2 + pD x) encBits encUnary).tidy) pD_pt.tidy
  exact ((ComputableTidilyInPolyTime.map intQ_pt.tidy).comp h).computableInPolyTime

@[fun_prop]
theorem pN_pt : ComputableInPolyTime pN encBits encRat :=
  natQ_pt.comp (getD_pt cTs_pt
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => 2 + pD x + pD x) encBits encUnary))

@[fun_prop]
theorem pLen_pt : ComputableInPolyTime pLen encBits encUnary :=
  capNat_pt len_pt (getD_pt oTs_pt
    (by fun_prop : ComputableInPolyTime (fun x : List Bool => 2 + pD x + pK x) encBits encUnary))

theorem fstN {β : Type} {encB : β ↪ List Bool} {f : List Bool → β}
    (hf : ComputableInPolyTime f encBits encB) :
    ComputableInPolyTime (fun p : List Bool × ℕ => f p.1) encXN encB :=
  hf.comp (g := fun p : List Bool × ℕ => p.1) (by fun_prop)

@[fun_prop]
theorem entTok_pt : ComputableInPolyTime entTok encXN (encList encBits) := by
  unfold entTok
  have hd := fstN pD_pt
  have hk := fstN pK_pt
  have hq : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encXN encUnary := by fun_prop
  have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => 3 + pD p.1 + pK p.1) encXN encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 * (pD p.1 + pK p.1 + 1)) encXN encUnary := by fun_prop
  have h3 : ComputableInPolyTime (fun p : List Bool × ℕ => pD p.1 + pK p.1 + 1) encXN encUnary := by fun_prop
  exact (ComputableTidilyInPolyTime.listTakeWithInput
    (ComputableTidilyInPolyTime.listDropWithInput
      (ComputableTidilyInPolyTime.listDropWithInput (fstN oTs_pt).tidy h1.tidy) h2.tidy) h3.tidy).computableInPolyTime

@[fun_prop]
theorem entOf_pt : ComputableInPolyTime entOf encXN encEnt := by
  unfold entOf
  have hd := fstN pD_pt
  have hk := fstN pK_pt
  have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => ((entTok p).take (pD p.1)).map intQ) encXN (encList encRat) :=
    ((ComputableTidilyInPolyTime.map intQ_pt.tidy).comp
      (ComputableTidilyInPolyTime.listTakeWithInput entTok_pt.tidy hd.tidy)).computableInPolyTime
  have h2 : ComputableInPolyTime (fun p : List Bool × ℕ => (((entTok p).drop (pD p.1)).take (pK p.1)).map ratOf)
      encXN (encList encRat) :=
    ((ComputableTidilyInPolyTime.map ratOf_pt.tidy).comp
      (ComputableTidilyInPolyTime.listTakeWithInput
        (ComputableTidilyInPolyTime.listDropWithInput entTok_pt.tidy hd.tidy) hk.tidy)).computableInPolyTime
  have h3 : ComputableInPolyTime (fun p : List Bool × ℕ => ratOf ((entTok p).getD (pD p.1 + pK p.1) [])) encXN encRat :=
    ratOf_pt.comp (getD_pt entTok_pt
      (by fun_prop : ComputableInPolyTime (fun p : List Bool × ℕ => pD p.1 + pK p.1) encXN encUnary))
  exact ComputableInPolyTime.prod h1 (ComputableInPolyTime.prod h2 h3)

@[fun_prop]
theorem pE_pt : ComputableInPolyTime pE encBits (encList encEnt) := by
  unfold pE
  have hr : ComputableInPolyTime (fun x : List Bool => List.range (pLen x)) encBits (encList encUnary) :=
    ComputableTidilyInPolyTime.range.computableInPolyTime.comp pLen_pt
  exact (ComputableTidilyInPolyTime.mapWithInput (f := fun (x : List Bool) i => entOf (x, i))
    hr.tidy entOf_pt.tidy).computableInPolyTime

theorem parseA_pt : ComputableInPolyTime (fun x : List Bool => (oneIdx x, pD x, pK x, x.length)) encBits
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
  ComputableInPolyTime.prod oneIdx_pt (ComputableInPolyTime.prod pD_pt (ComputableInPolyTime.prod pK_pt len_pt))

theorem parseB_pt : ComputableInPolyTime (fun x : List Bool => (pR x, pZ x, pN x)) encBits
    (encPair (encList encRat) (encPair (encList encRat) encRat)) :=
  ComputableInPolyTime.prod pR_pt (ComputableInPolyTime.prod pZ_pt pN_pt)

theorem parseC_pt : ComputableInPolyTime
    (fun x : List Bool => ((oneIdx x, pD x, pK x, x.length), (pR x, pZ x, pN x))) encBits
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList encRat) (encPair (encList encRat) encRat))) :=
  ComputableInPolyTime.prod parseA_pt parseB_pt

set_option maxHeartbeats 1000000 in
theorem parse_pt : ComputableInPolyTime parse encBits encCtx :=
  ComputableInPolyTime.prod parseC_pt pE_pt

theorem coreParse_pt : ComputableInPolyTime coreParse encBits (encList encEnt) :=
  ComputableInPolyTime.comp coreOut_pt parse_pt

theorem roundF_pt : ComputableInPolyTime roundF encBits encBits :=
  ComputableInPolyTime.comp certBits_pt coreParse_pt

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW

section Dedupe
variable {d k : ℕ}

abbrev A (d k : ℕ) := (Fin d → ℤ) × (Fin k → ℚ) × ℕ

def κ (e : A d k) : (Fin d → ℤ) × (Fin k → ℚ) := (e.1, e.2.1)

def stepS (e : A d k) (acc : List (A d k)) : List (A d k) :=
  if acc.any (fun h => decide ((h.1, h.2.1) = (e.1, e.2.1))) then
    acc.map (fun h => if (h.1, h.2.1) = (e.1, e.2.1) then (h.1, h.2.1, h.2.2 + e.2.2) else h)
  else e :: acc

def tot (l : List (A d k)) (key : (Fin d → ℤ) × (Fin k → ℚ)) : ℕ :=
  ((l.filter fun h => decide (κ h = key)).map fun h => h.2.2).sum

lemma tot_cons (a : A d k) (l : List (A d k)) (key : (Fin d → ℤ) × (Fin k → ℚ)) :
    tot (a :: l) key = (if κ a = key then a.2.2 else 0) + tot l key := by
  unfold tot
  by_cases h : κ a = key
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

lemma tot_eq_zero (l : List (A d k)) (key : (Fin d → ℤ) × (Fin k → ℚ)) (h : key ∉ l.map κ) :
    tot l key = 0 := by
  unfold tot
  have : l.filter (fun h => decide (κ h = key)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [decide_eq_true_eq]
    intro heq
    exact h (heq ▸ List.mem_map_of_mem ha)
  rw [this]; rfl

theorem foldr_stepS (l : List (A d k)) :
    l.foldr stepS [] = ((firstsBy κ l.reverse).reverse).map fun e => (e.1, e.2.1, tot l (κ e)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.reverse_cons, firstsBy_snoc]
    obtain ⟨-, hsub, hkeys⟩ := firstsBy_props κ l.reverse
    set F := firstsBy κ l.reverse with hF
    have hany : (((F.reverse).map fun e => ((e.1, e.2.1, tot l (κ e)) : A d k)).any
        (fun h => decide ((h.1, h.2.1) = (a.1, a.2.1)))) = decide (κ a ∈ l.reverse.map κ) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      rw [← hkeys (κ a)]
      constructor
      · rintro ⟨h, hh, heq⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hh
        exact List.mem_map.mpr ⟨e, List.mem_reverse.mp he, heq⟩
      · intro h
        obtain ⟨e, he, heq⟩ := List.mem_map.mp h
        exact ⟨_, List.mem_map.mpr ⟨e, List.mem_reverse.mpr he, rfl⟩, heq⟩
    unfold stepS
    rw [hany]
    by_cases hmem : κ a ∈ l.reverse.map κ
    · simp only [hmem, decide_true, if_true, List.append_nil, List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply, tot_cons]
      by_cases hk : κ e = κ a
      · have hk' : (e.1, e.2.1) = (a.1, a.2.1) := hk
        simp [hk', hk.symm, Nat.add_comm]
      · have hk' : ¬ (e.1, e.2.1) = (a.1, a.2.1) := hk
        have hk'' : ¬ κ a = κ e := fun h => hk h.symm
        simp [hk', hk'']
    · simp only [hmem, decide_false, Bool.false_eq_true, if_false, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons]
      have hmem' : κ a ∉ l.map κ := by
        intro h; exact hmem (by simpa using h)
      congr 1
      · rw [tot_cons, tot_eq_zero l (κ a) hmem']; simp
      · apply List.map_congr_left
        intro e he
        have he' : e ∈ l.reverse := hsub e (List.mem_reverse.mp he)
        have hne : ¬ κ a = κ e := by
          intro h
          exact hmem (h ▸ List.mem_map_of_mem he')
        simp [tot_cons, hne]

def toO (e : A d k) : Ent := (List.ofFn fun i => (e.1 i : ℚ), List.ofFn e.2.1, (e.2.2 : ℚ))

def gK (p : (Fin d → ℤ) × (Fin k → ℚ)) : Key := (List.ofFn fun i => (p.1 i : ℚ), List.ofFn p.2)

lemma gK_inj : Function.Injective (gK (d := d) (k := k)) := by
  intro p p' h
  have h1 : (List.ofFn fun i => (p.1 i : ℚ)) = List.ofFn fun i => (p'.1 i : ℚ) := congrArg Prod.fst h
  have h2 : List.ofFn p.2 = List.ofFn p'.2 := congrArg Prod.snd h
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  refine Prod.ext ?_ e2
  funext i
  exact_mod_cast congrFun e1 i

lemma keyE_toO (e : A d k) : keyE (toO e) = gK (κ e) := rfl

lemma multOf_toO (l : List (A d k)) (e : A d k) :
    multOf (l.map toO, toO e) = ((tot l (κ e) : ℕ) : ℚ) := by
  unfold multOf tot
  show (((l.map toO).filter fun h => decide (keyE h = keyE (toO e))).map fun h => h.2.2).sum = _
  rw [List.filter_map, List.map_map]
  have hf : (l.filter ((fun h => decide (keyE h = keyE (toO e))) ∘ toO)) =
      l.filter fun h => decide (κ h = κ e) := by
    apply List.filter_congr
    intro h _
    simp only [Function.comp_apply, keyE_toO]
    exact decide_eq_decide.mpr ⟨fun hh => gK_inj hh, fun hh => by rw [hh]⟩
  rw [hf]
  induction (l.filter fun h => decide (κ h = κ e)) with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]; rfl

theorem dedupe_toO (l : List (A d k)) : dedupe (l.map toO) = (l.foldr stepS []).map toO := by
  rw [foldr_stepS]
  unfold dedupe
  rw [← List.map_reverse, firstsBy_map κ keyE toO gK gK_inj keyE_toO, ← List.map_reverse, List.map_map,
    List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  rw [multOf_toO]
  rfl

lemma intTokQ_cast (z : ℤ) : intTokQ (z : ℚ) = bits (sInt z) := by
  unfold intTokQ
  rw [bits_sInt, Rat.num_intCast]

lemma natTokQ_cast (n : ℕ) : natTokQ (n : ℚ) = bits (sNat n) := by
  unfold natTokQ
  rw [bits_sNat, Rat.num_natCast]
  rfl

lemma entToksB_toO (e : A d k) : entToksB (toO e) = (RW.entT e).map bits := by
  unfold entToksB toO RW.entT
  simp only [List.map_ofFn, Function.comp_def, intTokQ_cast, natTokQ_cast, bits_sRat, List.map_append,
    intToks, vecToks, List.map_cons, List.map_nil, List.append_assoc]

theorem certBits_toO (l : List (A d k)) : certBits (l.map toO) = bits (IntConeFPT.encCert l) := by
  unfold certBits
  rw [RW.encCert_join, List.length_map, ← bits_sNat]
  have : (l.map toO).flatMap entToksB = (l.flatMap RW.entT).map bits := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun e _ => entToksB_toO e
  rw [this, show bits (sNat l.length) :: (l.flatMap RW.entT).map bits = (RW.certToks l).map bits from rfl,
    serialize_bits]
  rfl

end Dedupe

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW IntConeFPT

lemma range_map_ofFn {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn fun i : Fin n => f (i : ℕ) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

lemma range_map_finRange {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = (List.finRange n).map fun (i : Fin n) => f (i : ℕ) := by
  rw [range_map_ofFn, List.ofFn_eq_map]

lemma zipIdx_eq {α : Type} (l : List α) :
    l.zipIdx = (List.finRange l.length).map fun idx => (l.get idx, (idx : ℕ)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

lemma getD_ofFn {β : Type} {n : ℕ} (f : Fin n → β) (i : Fin n) (dflt : β) :
    (List.ofFn f).getD (i : ℕ) dflt = f i := by
  rw [List.getD_eq_getElem?_getD]
  simp

section Core
variable {d k : ℕ}

abbrev B (d k : ℕ) := (Fin d → ℤ) × (Fin k → ℚ) × ℚ

def toE (e : B d k) : Ent := (List.ofFn fun i => (e.1 i : ℚ), List.ofFn e.2.1, e.2.2)

variable (r : Residue d) (z : Fin d → ℤ) (n : ℕ) (rep : List (B d k))

def Sq (e : B d k) : ℕ := ⌊e.2.2⌋₊
def Sδ (e : B d k) : ℚ := e.2.2 - (Sq e : ℚ)
def Sρ (e : B d k) : ℕ := ⌊((2 ^ d : ℕ) : ℚ) * Sδ e⌋₊
def Sℓ : ℕ := n - (rep.map Sq).sum
def SpoolIdx : List (Fin rep.length) :=
  (List.finRange rep.length).flatMap fun idx => List.replicate (Sρ (rep.get idx)) idx
def Sused : List (Fin rep.length) := (SpoolIdx rep).take (2 ^ d * (Sℓ n rep - 1))
def Schunk (j : ℕ) : List (Fin rep.length) := ((Sused n rep).drop (j * 2 ^ d)).take (2 ^ d)

def C0 (cap : ℕ) : Ctx :=
  (((2 ^ d, d, k, cap), (List.ofFn fun i => (((r i : ℕ)) : ℚ), List.ofFn fun i => (z i : ℚ), (n : ℚ))),
    rep.map toE)

lemma qf_eq (θ : ℚ) : qf θ = ((⌊θ⌋₊ : ℕ) : ℚ) := by
  unfold qf; rw [Int.floor_toNat]

lemma qf_toE (e : B d k) : qf (toE e).2.2 = ((Sq e : ℕ) : ℚ) := qf_eq _

lemma df_toE (e : B d k) : df (toE e).2.2 = Sδ e := by
  unfold df Sδ; rw [qf_toE]; rfl

lemma sumq (cap : ℕ) : ((C0 r z n rep cap).2.map fun e => qf e.2.2).sum = (((rep.map Sq).sum : ℕ) : ℚ) := by
  show ((rep.map toE).map fun e => qf e.2.2).sum = _
  rw [List.map_map]
  induction rep with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_add, ih, qf_toE]

lemma ellQ_eq (cap : ℕ) : ellQ (C0 r z n rep cap) = ((Sℓ n rep : ℕ) : ℚ) := by
  unfold ellQ
  rw [sumq]
  show max ((n : ℚ) - (((rep.map Sq).sum : ℕ) : ℚ)) 0 = ((n - (rep.map Sq).sum : ℕ) : ℚ)
  by_cases h : (rep.map Sq).sum ≤ n
  · rw [Nat.cast_sub h]
    exact max_eq_left (by
      have : (((rep.map Sq).sum : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
      linarith)
  · have h' : n - (rep.map Sq).sum = 0 := by omega
    rw [h', Nat.cast_zero]
    exact max_eq_right (by
      have : (n : ℚ) ≤ (((rep.map Sq).sum : ℕ) : ℚ) := by exact_mod_cast (by omega : n ≤ (rep.map Sq).sum)
      linarith)

lemma delta_bounds (e : B d k) (he : 0 < e.2.2) : 0 ≤ Sδ e ∧ Sδ e < 1 := by
  unfold Sδ Sq
  constructor
  · have := Nat.floor_le he.le
    linarith
  · have := Nat.lt_floor_add_one e.2.2
    linarith

lemma ell_le (hpos : ∀ e ∈ rep, 0 < e.2.2) (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ)) :
    Sℓ n rep ≤ rep.length := by
  have key : ((n : ℚ)) - (((rep.map Sq).sum : ℕ) : ℚ) ≤ (rep.length : ℚ) := by
    rw [← hsum]
    clear hsum
    induction rep with
    | nil => simp
    | cons a t ih =>
      have ha := (delta_bounds a (hpos a (by simp))).2
      have ht := ih (fun e he => hpos e (by simp [he]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      unfold Sδ at ha
      linarith
  unfold Sℓ
  by_cases h : (rep.map Sq).sum ≤ n
  · have : ((n - (rep.map Sq).sum : ℕ) : ℚ) ≤ (rep.length : ℚ) := by rw [Nat.cast_sub h]; exact key
    exact_mod_cast this
  · omega

lemma ellU_eq (cap : ℕ) (hcap : rep.length ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2)
    (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ)) : ellU (C0 r z n rep cap) = Sℓ n rep := by
  unfold ellU
  rw [ellQ_eq]
  show min cap (⌊((Sℓ n rep : ℕ) : ℚ)⌋.toNat) = _
  rw [Int.floor_natCast, Int.toNat_natCast]
  exact min_eq_right (le_trans (ell_le n rep hpos hsum) hcap)

lemma PQ_C0 (cap : ℕ) : PQ (C0 r z n rep cap) = ((2 ^ d : ℕ) : ℚ) := rfl

lemma rho_le (e : B d k) (he : 0 < e.2.2) : Sρ e ≤ 2 ^ d := by
  unfold Sρ
  obtain ⟨h0, h1⟩ := delta_bounds e he
  apply Nat.floor_le_of_le
  have hP : (0 : ℚ) ≤ ((2 ^ d : ℕ) : ℚ) := Nat.cast_nonneg _
  nlinarith

lemma rhoU_eq (cap : ℕ) (hP : 2 ^ d ≤ cap) (e : B d k) (he : 0 < e.2.2) :
    rhoU (C0 r z n rep cap, e.2.2) = Sρ e := by
  unfold rhoU
  show min cap (⌊PQ (C0 r z n rep cap) * df e.2.2⌋.toNat) = _
  rw [PQ_C0, show df e.2.2 = Sδ e from df_toE e, Int.floor_toNat]
  exact min_eq_right (le_trans (rho_le e he) hP)

lemma pool_eq (cap : ℕ) (hP : 2 ^ d ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2) :
    pool (C0 r z n rep cap) = (SpoolIdx rep).map Fin.val := by
  unfold pool SpoolIdx
  show ((rep.map toE).zipIdx).flatMap (fun ei => List.replicate (rhoU (C0 r z n rep cap, ei.1.2.2)) ei.2) = _
  rw [List.zipIdx_map, List.flatMap_map, zipIdx_eq rep, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro idx _
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, List.map_replicate]
  rw [show (toE (rep.get idx)).2.2 = (rep.get idx).2.2 from rfl,
    rhoU_eq r z n rep cap hP (rep.get idx) (hpos _ (List.get_mem _ _))]

lemma used_eq (cap : ℕ) (hP : 2 ^ d ≤ cap) (hcap : rep.length ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2)
    (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ)) :
    used (C0 r z n rep cap) = (Sused n rep).map Fin.val := by
  unfold used Sused
  rw [pool_eq r z n rep cap hP hpos, ellU_eq r z n rep cap hcap hpos hsum, List.map_take]
  rfl

lemma chunk_eq (cap : ℕ) (hP : 2 ^ d ≤ cap) (hcap : rep.length ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2)
    (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ)) (j : ℕ) :
    chunkAt (C0 r z n rep cap, j) = (Schunk n rep j).map Fin.val := by
  unfold chunkAt Schunk
  show ((used (C0 r z n rep cap)).drop (j * 2 ^ d)).take (2 ^ d) = _
  rw [used_eq r z n rep cap hP hcap hpos hsum, List.map_take, List.map_drop]

lemma entAt_eq (cap : ℕ) (idx : Fin rep.length) :
    entAt (C0 r z n rep cap, (idx : ℕ)) = toE (rep.get idx) := by
  unfold entAt
  show (rep.map toE).getD (idx : ℕ) ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD]
  simp

def SxAvg (j : ℕ) (i : Fin d) : ℤ :=
  ((r i : ℕ) : ℤ) + ((Schunk n rep j).map fun idx => ((rep.get idx).1 i - ((r i : ℕ) : ℤ)) / (2 ^ d : ℤ)).sum
def SuAvg (j : ℕ) (i : Fin k) : ℚ :=
  ((Schunk n rep j).map fun idx => (rep.get idx).2.1 i).sum / ((2 ^ d : ℕ) : ℚ)
def Sβ (idx : Fin rep.length) : ℚ :=
  Sδ (rep.get idx) - ((Sused n rep).count idx : ℚ) / ((2 ^ d : ℕ) : ℚ)
def SxFinal (i : Fin d) : ℤ :=
  z i - (rep.map fun e => (Sq e : ℤ) * e.1 i).sum -
    ((List.finRange (Sℓ n rep - 1)).map fun (j : Fin (Sℓ n rep - 1)) => SxAvg r n rep (j : ℕ) i).sum
def SuFinal (i : Fin k) : ℚ :=
  ((List.finRange rep.length).map fun idx => Sβ n rep idx * (rep.get idx).2.1 i).sum

variable (cap : ℕ) (hP : 2 ^ d ≤ cap) (hcap : rep.length ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2)
  (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ))

lemma rAt_eq (j : ℕ) (i : Fin d) : rAt ((C0 r z n rep cap, j), (i : ℕ)) = (((r i : ℕ)) : ℚ) := by
  unfold rAt
  exact getD_ofFn _ i 0

include hP hcap hpos hsum in
lemma xTerm_eq (j : ℕ) (i : Fin d) :
    xTerm ((C0 r z n rep cap, j), (i : ℕ)) = ((SxAvg r n rep j i : ℤ) : ℚ) := by
  unfold xTerm SxAvg
  show rAt ((C0 r z n rep cap, j), (i : ℕ)) + ((chunkAt (C0 r z n rep cap, j)).map fun idx =>
    ((⌊((entAt (C0 r z n rep cap, idx)).1.getD (i : ℕ) 0 - rAt ((C0 r z n rep cap, j), (i : ℕ))) /
      PQ (C0 r z n rep cap)⌋ : ℤ) : ℚ)).sum = _
  rw [rAt_eq, chunk_eq r z n rep cap hP hcap hpos hsum, List.map_map, PQ_C0, Int.cast_add,
    Int.cast_list_sum, List.map_map, Int.cast_natCast]
  congr 2
  apply List.map_congr_left
  intro idx _
  simp only [Function.comp_apply]
  rw [entAt_eq, show (toE (rep.get idx)).1.getD (i : ℕ) 0 = ((rep.get idx).1 i : ℚ) from getD_ofFn _ i 0]
  have h1 : (((rep.get idx).1 i : ℚ)) - (((r i : ℕ)) : ℚ) = (((rep.get idx).1 i - ((r i : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [h1, Rat.floor_intCast_div_natCast]
  push_cast
  rfl

include hP hcap hpos hsum in
lemma xAvgAt_eq (j : ℕ) :
    xAvgAt (C0 r z n rep cap, j) = List.ofFn fun i => ((SxAvg r n rep j i : ℤ) : ℚ) := by
  unfold xAvgAt
  show (List.range d).map (fun i => xTerm ((C0 r z n rep cap, j), i)) = _
  rw [range_map_ofFn]
  congr 1
  funext i
  exact xTerm_eq r z n rep cap hP hcap hpos hsum j i

include hP hcap hpos hsum in
lemma uTerm_eq (j : ℕ) (i : Fin k) :
    uTerm ((C0 r z n rep cap, j), (i : ℕ)) = SuAvg n rep j i := by
  unfold uTerm SuAvg
  show ((chunkAt (C0 r z n rep cap, j)).map fun idx =>
    (entAt (C0 r z n rep cap, idx)).2.1.getD (i : ℕ) 0).sum / PQ (C0 r z n rep cap) = _
  rw [chunk_eq r z n rep cap hP hcap hpos hsum, List.map_map, PQ_C0]
  congr 2
  apply List.map_congr_left
  intro idx _
  simp only [Function.comp_apply]
  rw [entAt_eq]
  exact getD_ofFn _ i 0

include hP hcap hpos hsum in
lemma uAvgAt_eq (j : ℕ) : uAvgAt (C0 r z n rep cap, j) = List.ofFn fun i => SuAvg n rep j i := by
  unfold uAvgAt
  show (List.range k).map (fun i => uTerm ((C0 r z n rep cap, j), i)) = _
  rw [range_map_ofFn]
  congr 1
  funext i
  exact uTerm_eq r z n rep cap hP hcap hpos hsum j i

include hP hcap hpos hsum in
lemma beta_eq (idx : Fin rep.length) : betaAt (C0 r z n rep cap, (idx : ℕ)) = Sβ n rep idx := by
  unfold betaAt Sβ
  show df (entAt (C0 r z n rep cap, (idx : ℕ))).2.2 -
    (((used (C0 r z n rep cap)).count (idx : ℕ) : ℕ) : ℚ) / PQ (C0 r z n rep cap) = _
  rw [entAt_eq, df_toE, used_eq r z n rep cap hP hcap hpos hsum, PQ_C0,
    List.count_map_of_injective _ _ Fin.val_injective]

include hP hcap hpos hsum in
lemma xFin_eq (i : Fin d) : xFin (C0 r z n rep cap, (i : ℕ)) = ((SxFinal r z n rep i : ℤ) : ℚ) := by
  unfold xFin SxFinal
  show (List.ofFn fun i => (z i : ℚ)).getD (i : ℕ) 0 -
    ((rep.map toE).map fun e => qf e.2.2 * e.1.getD (i : ℕ) 0).sum -
    ((List.range (ellU (C0 r z n rep cap) - 1)).map fun j => xTerm ((C0 r z n rep cap, j), (i : ℕ))).sum = _
  rw [getD_ofFn, ellU_eq r z n rep cap hcap hpos hsum, range_map_finRange, Int.cast_sub, Int.cast_sub,
    Int.cast_list_sum, Int.cast_list_sum]
  simp only [List.map_map]
  congr 1
  · congr 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    rw [qf_toE, show (toE e).1.getD (i : ℕ) 0 = (e.1 i : ℚ) from getD_ofFn _ i 0]
    push_cast
    rfl
  · congr 1
    apply List.map_congr_left
    intro j _
    exact xTerm_eq r z n rep cap hP hcap hpos hsum j i

include hP hcap hpos hsum in
lemma uFin_eq (i : Fin k) : uFin (C0 r z n rep cap, (i : ℕ)) = SuFinal n rep i := by
  unfold uFin SuFinal
  show ((List.range (rep.map toE).length).map fun idx =>
    betaAt (C0 r z n rep cap, idx) * (entAt (C0 r z n rep cap, idx)).2.1.getD (i : ℕ) 0).sum = _
  rw [List.length_map, range_map_finRange]
  congr 1
  apply List.map_congr_left
  intro idx _
  rw [beta_eq r z n rep cap hP hcap hpos hsum, entAt_eq]
  congr 1
  exact getD_ofFn _ i 0

end Core

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW IntConeFPT

section Raw
variable {d k : ℕ} (r : Residue d) (z : Fin d → ℤ) (n : ℕ) (rep : List (B d k))

def Sraw : List (A d k) :=
  if Sℓ n rep = 0 then rep.map fun e => (e.1, e.2.1, Sq e)
  else (rep.filterMap fun e => if Sq e = 0 then none else some (e.1, e.2.1, Sq e)) ++
    ((List.finRange (Sℓ n rep - 1)).map fun (j : Fin (Sℓ n rep - 1)) =>
      (SxAvg r n rep (j : ℕ), SuAvg n rep (j : ℕ), 1)) ++
    [(SxFinal r z n rep, SuFinal n rep, 1)]

def Sout : List (A d k) := (Sraw r z n rep).foldr stepS []

lemma toOut_toE (e : B d k) : toOut (toE e) = toO ((e.1, e.2.1, Sq e) : A d k) := by
  unfold toOut toO
  rw [qf_toE]
  rfl

lemma filter_part (l : List (B d k)) :
    ((l.map toE).filter fun e => decide (0 < qf e.2.2)).map toOut =
      (l.filterMap fun e => if Sq e = 0 then none else some ((e.1, e.2.1, Sq e) : A d k)).map toO := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.filter_cons, List.filterMap_cons]
    by_cases h : Sq a = 0
    · have h' : ¬ (0 < qf (toE a).2.2) := by rw [qf_toE, h]; simp
      simp only [h', decide_false, Bool.false_eq_true, if_false, h, if_true]
      exact ih
    · have h' : 0 < qf (toE a).2.2 := by
        rw [qf_toE]; exact_mod_cast Nat.pos_of_ne_zero h
      simp only [h', decide_true, if_true, h, if_false, List.map_cons, toOut_toE, ih]

variable (cap : ℕ) (hP : 2 ^ d ≤ cap) (hcap : rep.length ≤ cap) (hpos : ∀ e ∈ rep, 0 < e.2.2)
  (hsum : (rep.map fun e => e.2.2).sum = (n : ℚ))

include hP hcap hpos hsum in
theorem raw_eq : rawOf (C0 r z n rep cap) = (Sraw r z n rep).map toO := by
  unfold rawOf Sraw
  have hcond : decide (ellQ (C0 r z n rep cap) ≤ 0) = decide (Sℓ n rep = 0) := by
    rw [ellQ_eq]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]; simp⟩
    have : ((Sℓ n rep : ℕ) : ℚ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    exact_mod_cast this
  rw [hcond]
  by_cases h0 : Sℓ n rep = 0
  · simp only [h0, decide_true, if_true]
    show (rep.map toE).map toOut = _
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun e _ => toOut_toE e
  · simp only [h0, decide_false, Bool.false_eq_true, if_false, List.map_append]
    show ((rep.map toE).filter fun e => decide (0 < qf e.2.2)).map toOut ++
      (((List.range (ellU (C0 r z n rep cap) - 1)).map fun j => avgEnt (C0 r z n rep cap, j)) ++
        [finEnt (C0 r z n rep cap)]) = _
    rw [filter_part, ellU_eq r z n rep cap hcap hpos hsum, range_map_finRange, List.append_assoc]
    congr 2
    · rw [List.map_map]
      apply List.map_congr_left
      intro j _
      unfold avgEnt toO
      simp only [Function.comp_apply]
      rw [xAvgAt_eq r z n rep cap hP hcap hpos hsum, uAvgAt_eq r z n rep cap hP hcap hpos hsum]
      simp
    · unfold finEnt toO
      show [((List.range d).map (fun i => xFin (C0 r z n rep cap, i)),
        (List.range k).map (fun i => uFin (C0 r z n rep cap, i)), (1 : ℚ))] = _
      rw [range_map_ofFn, range_map_ofFn]
      simp only [List.map_cons, List.map_nil, Nat.cast_one]
      congr 3
      · funext i; exact xFin_eq r z n rep cap hP hcap hpos hsum i
      · congr 1
        funext i; exact uFin_eq r z n rep cap hP hcap hpos hsum i

include hP hcap hpos hsum in
theorem core_eq : coreOut (C0 r z n rep cap) = (Sout r z n rep).map toO := by
  unfold coreOut Sout
  rw [raw_eq r z n rep cap hP hcap hpos hsum, dedupe_toO]

end Raw

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW IntConeFPT

section Parse
variable {d k : ℕ}

def eT (e : B d k) : List (List Sym) := intToks e.1 ++ vecToks e.2.1 ++ [sRat e.2.2]

def oT (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List (B d k)) : List (List Sym) :=
  sRat o.1 :: (vecToks o.2.1.1 ++ (vecToks o.2.1.2 ++
    (sRat o.2.2.1 :: sNat o.2.2.2.length :: o.2.2.2.flatMap eT)))

lemma encOracle_join' (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List (B d k)) :
    encOracle o = join (oT o) := by
  have hents : (o.2.2.2.flatMap fun e => encGen e.1 e.2.1 ++ OnlineCRS.Combine.encRat e.2.2 ++ [3]) =
      join (o.2.2.2.flatMap eT) := by
    rw [join_flatMap]
    apply List.flatMap_congr
    intro e _
    simp [encGen, eT, join_append, encIntVec_join, encVec_join, List.append_assoc]
  unfold encOracle oT
  rw [hents]
  simp only [join_cons', join_append, encVec_join, List.append_assoc, List.cons_append, List.nil_append]

lemma no3_oT (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List (B d k)) : No3 (oT o) := by
  unfold oT
  refine No3.cons (three_not_mem_sRat _) ((No3.vec _).append ((No3.vec _).append
    (No3.cons (three_not_mem_sRat _) (No3.cons (three_not_mem_sNat _) (No3.flatMap fun e => ?_)))))
  exact ((No3.int _).append (No3.vec _)).append (No3.cons (three_not_mem_sRat _) No3.nil)

lemma eT_length (e : B d k) : (eT e).length = d + k + 1 := by
  simp [eT, intToks, vecToks]; omega

def cT (r : Residue d) (z : Fin d → ℤ) (n : ℕ) : List (List Sym) :=
  sNat d :: sNat k :: ((List.ofFn fun i => sNat (r i)) ++ (intToks z ++ [sNat n]))

lemma ctx_join (r : Residue d) (z : Fin d → ℤ) (n : ℕ) :
    OnlineCRS.Combine.encNat d ++ [3] ++ OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++ encIntVec z ++
      OnlineCRS.Combine.encNat n ++ [3] = join (cT (k := k) r z n) := by
  unfold cT encResidue
  rw [encIntVec_join]
  simp [join, List.ofFn_eq_map, List.flatMap_map, List.flatMap_append, List.append_assoc]

lemma no3_cT (r : Residue d) (z : Fin d → ℤ) (n : ℕ) : No3 (cT (k := k) r z n) := by
  unfold cT
  refine No3.cons (three_not_mem_sNat _) (No3.cons (three_not_mem_sNat _) (No3.append ?_
    ((No3.int _).append (No3.cons (three_not_mem_sNat _) No3.nil))))
  intro t ht
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp ht
  exact three_not_mem_sNat _

lemma natQ_bits (m : ℕ) : natQ (bits (sNat m)) = (m : ℚ) := by
  unfold natQ; rw [natOf_bits]

lemma toE_of_toks (e : B d k) :
    ((((eT e).map bits).take d).map intQ, ((((eT e).map bits).drop d).take k).map ratOf,
      ratOf (((eT e).map bits).getD (d + k) [])) = toE e := by
  have hsplit : (eT e).map bits = (intToks e.1).map bits ++ ((vecToks e.2.1).map bits ++ [bits (sRat e.2.2)]) := by
    simp [eT, List.append_assoc]
  have h1 : ((intToks e.1).map bits).length = d := by simp [intToks]
  have h2 : ((vecToks e.2.1).map bits).length = k := by simp [vecToks]
  unfold toE
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (((eT e).map bits).take d).map intQ = _
    rw [hsplit, List.take_left' h1]
    simp [intToks, List.map_ofFn, Function.comp_def, intQ_bits]
  · show ((((eT e).map bits).drop d).take k).map ratOf = _
    rw [hsplit, List.drop_left' h1, List.take_left' h2]
    simp [vecToks, List.map_ofFn, Function.comp_def, ratOf_bits]
  · show ratOf (((eT e).map bits).getD (d + k) []) = _
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [h1, h2, ratOf_bits]

end Parse

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW IntConeFPT

section Spec
variable {d k : ℕ} (r : Residue d) (z : Fin d → ℤ) (n : ℕ)
  (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List (B d k))

def padW : List Sym :=
  List.replicate (2 ^ d) 0 ++ 1 :: ((join (cT (k := k) r z n)).flatMap (fun s => [(0 : Sym), s]) ++ 1 :: encOracle o)

lemma encOracle_cons : ∃ y0 y', encOracle o = y0 :: y' := by
  cases h : encOracle o with
  | nil =>
    have : 0 < (encOracle o).length := by
      simp [encOracle, OnlineCRS.Combine.encRat, OnlineCRS.Combine.encInt]
    rw [h] at this; simp at this
  | cons a t => exact ⟨a, t, rfl⟩

theorem parse_eq : parse (bits (padW r z n o)) = C0 r z n o.2.2.2 (bits (padW r z n o)).length := by
  set w := padW r z n o with hw
  set X := bits w with hX
  set ctx := join (cT (k := k) r z n) with hctx
  set y := encOracle o with hy
  obtain ⟨y0, y', hy0⟩ := encOracle_cons o
  have hpair0 : pair (0 : Sym) = [false, false] := by decide
  have hpair1 : pair (1 : Sym) = [false, true] := by decide
  have hXe : X = bits (List.replicate (2 ^ d) (0 : Sym)) ++ ([false, true] ++
      bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y)) := by
    rw [hX, hw, padW, bits_append, bits_cons, hpair1]
  have hreplen : (bits (List.replicate (2 ^ d) (0 : Sym))).length = 2 * 2 ^ d := by
    rw [bits_length, List.length_replicate]
  have hone : oneIdx X = 2 ^ d := by
    unfold oneIdx
    rw [hX, rows_bits, hw, padW, List.map_append, List.map_cons, hpair1]
    have := idxOf_first ([false, true] : List Bool) ((List.replicate (2 ^ d) (0 : Sym)).map pair)
      ((((join (cT (k := k) r z n)).flatMap (fun s => [(0 : Sym), s]) ++ 1 :: encOracle o)).map pair)
      (by simp [hpair0])
    simpa using this
  have hrest : restB X = bits (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y) := by
    unfold restB
    rw [hone, hXe, ← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hreplen]; rfl)
  have hun := unframe1 ctx y0 y'
  rw [← hy0] at hun
  have hcTs : cTs X = (cT (k := k) r z n).map bits := by
    unfold cTs
    rw [hrest, hun.1, hctx]
    exact tokens_bits _ (no3_cT r z n)
  have hoTs : oTs X = (oT o).map bits := by
    unfold oTs
    rw [hrest, hun.2]
    show tokens (bits (encOracle o)) = _
    rw [encOracle_join']
    exact tokens_bits _ (no3_oT o)
  have hXlen : X.length = 2 * (2 ^ d + 1 + (2 * ctx.length + 1 + y.length)) := by
    rw [hX, bits_length, hw, padW, List.length_append, List.length_replicate, List.length_cons,
      List.length_append, flatMap_frame_length, List.length_cons]
    have e1 : (join (cT (k := k) r z n)).length = ctx.length := rfl
    have e2 : (encOracle o).length = y.length := rfl
    omega
  have hcl : (cT (k := k) r z n).length ≤ ctx.length := join_length_ge _
  have hol : (oT o).length ≤ y.length := by rw [hy, encOracle_join']; exact join_length_ge _
  have hcTlen : (cT (k := k) r z n).length = 2 + d + d + 1 := by simp [cT, intToks]; omega
  have hoTlen : (oT o).length = 3 + d + k + o.2.2.2.length * (d + k + 1) := by
    have : (o.2.2.2.flatMap eT).length = o.2.2.2.length * (d + k + 1) := by
      induction o.2.2.2 with
      | nil => simp
      | cons e t ih => simp [List.flatMap_cons, eT_length, ih]; ring
    simp [oT, vecToks, this]; omega
  have hD : pD X = d := by
    unfold pD
    rw [hcTs, show ((cT (k := k) r z n).map bits).getD 0 [] = bits (sNat d) from rfl, natOf_bits]
    exact min_eq_right (by omega)
  have hK : pK X = k := by
    unfold pK
    rw [hcTs, show ((cT (k := k) r z n).map bits).getD 1 [] = bits (sNat k) from rfl, natOf_bits]
    exact min_eq_right (by omega)
  have hcsplit : (cT (k := k) r z n).map bits = [bits (sNat d), bits (sNat k)] ++
      ((List.ofFn fun i => sNat (r i)).map bits ++ ((intToks z).map bits ++ [bits (sNat n)])) := by
    simp [cT]
  have hl1 : ((List.ofFn fun i => sNat ((r i : ℕ))).map bits).length = d := by simp
  have hl2 : ((intToks z).map bits).length = d := by simp [intToks]
  have hR : pR X = List.ofFn fun i => (((r i : ℕ)) : ℚ) := by
    unfold pR
    rw [hD, hcTs, hcsplit, List.drop_left' (by rfl), List.take_left' hl1]
    simp [List.map_ofFn, Function.comp_def, natQ_bits]
  have hZ : pZ X = List.ofFn fun i => (z i : ℚ) := by
    unfold pZ
    rw [hD, hcTs, hcsplit, ← List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hl2]
    simp [intToks, List.map_ofFn, Function.comp_def, intQ_bits]
  have hN : pN X = (n : ℚ) := by
    unfold pN
    rw [hD, hcTs, hcsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp [intToks]; omega)]
    simp only [List.length_cons, List.length_nil, hl1, hl2]
    rw [show 2 + d + d - (0 + 1 + 1) - d - d = 0 by omega]
    exact natQ_bits n
  let hd0 : Toks := (sRat o.1 :: (vecToks o.2.1.1 ++ (vecToks o.2.1.2 ++ [sRat o.2.2.1]))).map bits
  let Es : List Toks := o.2.2.2.map fun e => (eT e).map bits
  have hosplit : (oT o).map bits = (hd0 ++ [bits (sNat o.2.2.2.length)]) ++ (Es.flatten ++ []) := by
    simp only [oT, hd0, Es, List.map_cons, List.map_append, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, List.map_flatMap, List.flatMap_def]
    rw [List.map_flatten, List.map_map]
    rfl
  have hhd0 : hd0.length = 2 + d + k := by simp [hd0, vecToks]; omega
  have hLen : pLen X = o.2.2.2.length := by
    unfold pLen
    rw [hD, hK, hoTs, hosplit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hhd0]),
      List.getElem?_append_right (by omega)]
    simp only [hhd0, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, natOf_bits]
    have : o.2.2.2.length ≤ o.2.2.2.length * (d + k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact min_eq_right (by omega)
  have hE : pE X = o.2.2.2.map toE := by
    unfold pE
    rw [hLen]
    have hch := chunks_append (d + k + 1) Es [] (by
      intro c hc
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
      simp [eT_length])
    have hEl : Es.length = o.2.2.2.length := by simp [Es]
    rw [hEl] at hch
    have hent : ∀ i, entTok (X, i) = ((Es.flatten ++ []).drop (i * (d + k + 1))).take (d + k + 1) := by
      intro i
      unfold entTok
      show (((oTs X).drop (3 + pD X + pK X)).drop (i * (pD X + pK X + 1))).take (pD X + pK X + 1) = _
      rw [hD, hK, hoTs, hosplit, List.drop_left' (by simp [hhd0]; omega)]
    have hmap : (List.range o.2.2.2.length).map (fun i => entOf (X, i)) =
        ((List.range o.2.2.2.length).map fun i => ((Es.flatten ++ []).drop (i * (d + k + 1))).take (d + k + 1)).map
          (fun tk => ((tk.take d).map intQ, ((tk.drop d).take k).map ratOf, ratOf (tk.getD (d + k) []))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      unfold entOf
      show (((entTok (X, i)).take (pD X)).map intQ, (((entTok (X, i)).drop (pD X)).take (pK X)).map ratOf,
        ratOf ((entTok (X, i)).getD (pD X + pK X) [])) = _
      rw [hD, hK, hent i]
      rfl
    rw [hmap, hch, List.map_map]
    apply List.map_congr_left
    intro e _
    exact toE_of_toks e
  unfold parse C0
  rw [hone, hD, hK, hR, hZ, hN, hE]

end Spec

end R6

open Turing Turing.MultiTapeTM

namespace R6
open MergeW PE RW IntConeFPT

section Fin
variable {d k : ℕ} (r : Residue d) (z : Fin d → ℤ) (n : ℕ)
  (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List (B d k))

theorem spec (hlen : o.2.2.2.length ≤ 2 ^ d) (hpos : ∀ e ∈ o.2.2.2, 0 < e.2.2)
    (hsum : (o.2.2.2.map fun e => e.2.2).sum = (n : ℚ)) :
    roundF (bits (padW r z n o)) = bits (encCert (Sout r z n o.2.2.2)) := by
  unfold roundF coreParse
  simp only [Function.comp_apply]
  have hP : 2 ^ d ≤ (bits (padW r z n o)).length := by
    rw [bits_length, padW, List.length_append, List.length_replicate]; omega
  rw [parse_eq, core_eq r z n o.2.2.2 _ hP (le_trans hlen hP) hpos hsum, certBits_toO]

lemma bound_arith (B C0 T U Y : ℕ) (hB : 4 ≤ B) (hT : T ≤ B ^ 5) (hU : U ≤ (2 * B + 2) ^ C0) (hY : Y ≤ 2 * B) :
    T + U + 2 * (Y + 1) ≤ B ^ (2 * C0 + 6) := by
  have h1 : (2 * B + 2) ^ C0 ≤ B ^ (2 * C0) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) C0
  have hBpos : 1 ≤ B := by omega
  have h2 : B ^ 5 ≤ B ^ (2 * C0 + 5) := Nat.pow_le_pow_right hBpos (by omega)
  have h3 : B ^ (2 * C0) ≤ B ^ (2 * C0 + 5) := Nat.pow_le_pow_right hBpos (by omega)
  have h4 : 2 * (Y + 1) ≤ B ^ (2 * C0 + 5) := by
    have : 2 * (Y + 1) ≤ B ^ 3 := by
      have h16 := Nat.mul_le_mul hB hB
      have h64 : 16 * B ≤ B * B * B := Nat.mul_le_mul_right B h16
      rw [show B ^ 3 = B * B * B by ring]
      omega
    exact le_trans this (Nat.pow_le_pow_right hBpos (by omega))
  have h5 : B ^ (2 * C0 + 6) = B * B ^ (2 * C0 + 5) := by ring
  rw [h5]
  have : 3 * B ^ (2 * C0 + 5) ≤ B * B ^ (2 * C0 + 5) := Nat.mul_le_mul_right _ (by omega)
  omega

lemma runsWithin_mono {M : Machine} {x y : List Sym} {T T' : ℝ} (h : RunsWithin M x y T) (hT : T ≤ T') :
    RunsWithin M x y T' := by
  obtain ⟨m, hm, hrun⟩ := h
  exact ⟨m, le_trans hm hT, hrun⟩

theorem final (C0 : ℕ) (M W : Machine)
    (hM : ∀ w out : List Sym, roundF (bits w) = bits out → RunsWithin M w out (((w.length : ℝ) + 2) ^ C0))
    (hW : ∀ (x y z' : List Sym) (T U : ℝ),
      RunsWithin IntConeFPT.Lemma6RoundProof.expand2dMachine x y T → RunsWithin M y z' U →
      RunsWithin W x z' (T + U + 2 * (y.length + 1)))
    (hd : 1 ≤ d) (hlen : o.2.2.2.length ≤ 2 ^ d) (hpos : ∀ e ∈ o.2.2.2, 0 < e.2.2)
    (hsum : (o.2.2.2.map fun e => e.2.2).sum = (n : ℚ)) :
    RunsWithin W
      ((OnlineCRS.Combine.encNat d ++ [3] ++ OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++ encIntVec z ++
        OnlineCRS.Combine.encNat n ++ [3]).flatMap (fun s => [(0 : Sym), s]) ++ 1 :: encOracle o)
      (encCert (Sout r z n o.2.2.2))
      ((((OnlineCRS.Combine.encNat d ++ [3] ++ OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++ encIntVec z ++
        OnlineCRS.Combine.encNat n ++ [3]).length : ℝ) + ((encOracle o).length : ℝ) + (2 ^ d : ℝ) + 2) ^
          (2 * C0 + 6)) := by
  set ctx := OnlineCRS.Combine.encNat d ++ [3] ++ OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++ encIntVec z ++
    OnlineCRS.Combine.encNat n ++ [3] with hctx
  have hcj : ctx = join (cT (k := k) r z n) := ctx_join r z n
  have hctx' : ctx = OnlineCRS.Combine.encNat d ++ 3 :: (OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++
      encIntVec z ++ OnlineCRS.Combine.encNat n ++ [3]) := by
    rw [hctx]; simp [List.append_assoc]
  have h1 := IntConeFPT.Lemma6RoundProof.expand2d_runs d (OnlineCRS.Combine.encNat k ++ [3] ++ encResidue r ++
      encIntVec z ++ OnlineCRS.Combine.encNat n ++ [3]) (encOracle o)
  simp only [] at h1
  rw [← hctx'] at h1
  have hpad : List.replicate (2 ^ d) (0 : Sym) ++ 1 :: (ctx.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: encOracle o) =
      padW r z n o := by rw [padW, hcj]
  rw [hpad] at h1
  have h2 := hM (padW r z n o) _ (spec r z n o hlen hpos hsum)
  have h3 := hW _ _ _ _ _ h1 h2
  refine runsWithin_mono h3 ?_
  have hplen : (padW r z n o).length = 2 ^ d + 1 + (2 * ctx.length + 1 + (encOracle o).length) := by
    rw [← hpad, List.length_append, List.length_replicate, List.length_cons, List.length_append,
      flatMap_frame_length, List.length_cons]
    omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hnat := bound_arith (ctx.length + (encOracle o).length + 2 ^ d + 2) C0
    ((ctx.length + 2 ^ d + 2) ^ 5) (((padW r z n o).length + 2) ^ C0) (padW r z n o).length
    (by omega) (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_left (by omega) C0) (by omega)
  have hcast : (((ctx.length + 2 ^ d + 2) ^ 5 + ((padW r z n o).length + 2) ^ C0 +
      2 * ((padW r z n o).length + 1) : ℕ) : ℝ) ≤
      (((ctx.length + (encOracle o).length + 2 ^ d + 2) ^ (2 * C0 + 6) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  convert hcast using 1

end Fin

end R6

end R6All

open OnlineCRS.Combine IntConeFPT in
theorem solution :
    let frame := fun (x y : List Sym) => x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y
    ∃ C : ℕ, ∃ P : Machine,
      ∀ (d k : ℕ), 1 ≤ d →
      ∀ (r : Residue d) (z : Fin d → ℤ) (n : ℕ), 1 ≤ n →
      ∀ (o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List ((Fin d → ℤ) × (Fin k → ℚ) × ℚ)),
        o.2.2.2.length ≤ 2 ^ d →
        (∀ e ∈ o.2.2.2, 0 < e.2.2) →
        (o.2.2.2.map fun e => e.2.2).sum = (n : ℚ) →
        let rep := o.2.2.2
        let q := fun e : (Fin d → ℤ) × (Fin k → ℚ) × ℚ => ⌊e.2.2⌋₊
        let δ := fun e : (Fin d → ℤ) × (Fin k → ℚ) × ℚ => e.2.2 - (q e : ℚ)
        let ρ := fun e : (Fin d → ℤ) × (Fin k → ℚ) × ℚ => ⌊((2 ^ d : ℕ) : ℚ) * δ e⌋₊
        let ℓ := n - (rep.map q).sum
        let poolIdx := (List.finRange rep.length).flatMap fun idx => List.replicate (ρ (rep.get idx)) idx
        let usedIdx := poolIdx.take (2 ^ d * (ℓ - 1))
        let chunk := fun j : Fin (ℓ - 1) => (usedIdx.drop (j.1 * 2 ^ d)).take (2 ^ d)
        let xAvg := fun (j : Fin (ℓ - 1)) (i : Fin d) =>
          ((r i : ℕ) : ℤ) + ((chunk j).map fun idx => ((rep.get idx).1 i - ((r i : ℕ) : ℤ)) / (2 ^ d : ℤ)).sum
        let uAvg := fun (j : Fin (ℓ - 1)) (i : Fin k) =>
          ((chunk j).map fun idx => (rep.get idx).2.1 i).sum / ((2 ^ d : ℕ) : ℚ)
        let β := fun idx : Fin rep.length => δ (rep.get idx) - (usedIdx.count idx : ℚ) / ((2 ^ d : ℕ) : ℚ)
        let xFinal := fun i : Fin d =>
          z i - (rep.map fun e => (q e : ℤ) * e.1 i).sum - ((List.finRange (ℓ - 1)).map fun j => xAvg j i).sum
        let uFinal := fun i : Fin k =>
          ((List.finRange rep.length).map fun idx => β idx * (rep.get idx).2.1 i).sum
        let raw : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ) :=
          if ℓ = 0 then rep.map fun e => (e.1, e.2.1, q e)
          else (rep.filterMap fun e => if q e = 0 then none else some (e.1, e.2.1, q e)) ++
               ((List.finRange (ℓ - 1)).map fun j => (xAvg j, uAvg j, 1)) ++
               [(xFinal, uFinal, 1)]
        let out : List ((Fin d → ℤ) × (Fin k → ℚ) × ℕ) :=
          raw.foldr (fun e acc =>
            if acc.any (fun h => decide ((h.1, h.2.1) = (e.1, e.2.1))) then
              acc.map (fun h => if (h.1, h.2.1) = (e.1, e.2.1) then (h.1, h.2.1, h.2.2 + e.2.2) else h)
            else e :: acc) []
        let ctx := encNat d ++ [3] ++ encNat k ++ [3] ++ encResidue r ++ encIntVec z ++ encNat n ++ [3]
        RunsWithin P (frame ctx (encOracle o)) (encCert out)
          (((ctx.length : ℝ) + ((encOracle o).length : ℝ) + (2 ^ d : ℝ) + 2) ^ C) := by
  intro frame
  obtain ⟨C0, M, hM⟩ := IntConeFPT.machine_of_polyTime R6.roundF R6.roundF_pt
  obtain ⟨W, hW⟩ := IntConeFPT.runsWithin_chain IntConeFPT.Lemma6RoundProof.expand2dMachine M
  refine ⟨2 * C0 + 6, W, ?_⟩
  intro d k hd r z n _ o hlen hpos hsum
  exact R6.final r z n o C0 M W (fun w out h => hM w out h) hW hd hlen hpos hsum
