-- Prove2me | solution 2 for VHC.profile_sublist_in_P
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T01:42:18.720707+00:00
-- url     : https://prove2.me/submissions/10cb0be1-bfea-4f45-8ce9-9c28d21124e2

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible


namespace VHC.BallotMatch
open CookPvsNP

inductive Reg where | pool | demand | backup | mismatch
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {pool,demand,backup,mismatch}
  complete := by intro j; cases j <;> simp

def st (p d b : List Sym) (bad : Bool) : Reg → List Sym
  | .pool => p | .demand => d | .backup => b
  | .mismatch => if bad then [.one] else []

private def live (h : Reg → Option Sym) := decide (h pool ≠ some Sym.nil ∨ h demand ≠ some Sym.nil)

private def advance (h : Reg → Option Sym) : Reg → StackAct Sym
  | .pool => if h pool = some .nil then .keep else .pop
  | .demand => if h demand = some .nil then .keep else .pop
  | .backup => match h demand with | some .nil | none => .keep | some x => .push x
  | .mismatch => if h mismatch=none ∧ h pool ≠ h demand then .push .one else .keep

def scan : StackProg Reg Sym := .loop live (.act advance)

private theorem scan_run (a b : List Sym) (ha : Sym.nil ∉ a) (hb : Sym.nil ∉ b)
    (p d save : List Sym) (bad : Bool) :
    ∃ n ≤ 3*(a.length+b.length)+1, scan.Exec
      (st (a ++ .nil::p) (b ++ .nil::d) save bad)
      (st (.nil::p) (.nil::d) (b.reverse++save) (bad || decide (a≠b))) n := by
  induction a generalizing b save bad with
  | nil =>
    induction b generalizing save bad with
    | nil => exact ⟨1,by decide,by simpa [scan] using (StackProg.Exec.loopFalse (test := live)
        (p := .act advance) (s := st (.nil::p) (.nil::d) save bad) (by rfl))⟩
    | cons y ys ih =>
      have hy : y ≠ .nil := by intro e; subst y; simp at hb
      obtain ⟨n,hn,rest⟩ := ih (fun e => hb (List.mem_cons_of_mem _ e)) (y::save) true
      let s := st (.nil::p) (y::(ys ++ .nil::d)) save bad
      have step : (StackProg.act advance).Exec s (st (.nil::p) (ys ++ .nil::d) (y::save) true) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases bad <;> cases y <;> simp_all [s,st,advance,StackProg.applyAct,StackAct.apply]
      have l := StackProg.Exec.loopTrue (test := live) (by simpa [s,st,live] using hy) step rest
      exact ⟨1+1+1+n,by simp at hn ⊢ <;> omega,by simpa [scan,s,List.reverse_cons,List.append_assoc] using l⟩
  | cons x xs ih =>
    have hx : x ≠ .nil := by intro e; subst x; simp at ha
    have ht : Sym.nil ∉ xs := fun e => ha (List.mem_cons_of_mem _ e)
    cases b with
    | nil =>
      obtain ⟨n,hn,rest⟩ := ih [] ht (by simp) save true
      let s := st (x::(xs ++ .nil::p)) (.nil::d) save bad
      have step : (StackProg.act advance).Exec s (st (xs ++ .nil::p) (.nil::d) save true) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases bad <;> simp_all [s,st,advance,StackProg.applyAct,StackAct.apply]
      have l := StackProg.Exec.loopTrue (test := live) (by simp [s,st,live,hx]) step rest
      exact ⟨1+1+1+n,by simp at hn ⊢ <;> omega,by simpa [scan,s] using l⟩
    | cons y ys =>
      have hy : y ≠ .nil := by intro e; subst y; simp at hb
      let flag := bad || decide (x≠y)
      obtain ⟨n,hn,rest⟩ := ih ys ht (fun e => hb (List.mem_cons_of_mem _ e)) (y::save) flag
      let s := st (x::(xs ++ .nil::p)) (y::(ys ++ .nil::d)) save bad
      have step : (StackProg.act advance).Exec s (st (xs ++ .nil::p) (ys ++ .nil::d) (y::save) flag) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j with
        | pool => simp [s,st,advance,StackProg.applyAct,hx,StackAct.apply]
        | demand => simp [s,st,advance,StackProg.applyAct,hy,StackAct.apply]
        | backup => cases y <;> simp_all only [ne_eq,not_true_eq_false] <;> rfl
        | mismatch => cases bad <;> by_cases e : x=y <;> simp [s,st,advance,flag,StackProg.applyAct,StackAct.apply,e]
      have l := StackProg.Exec.loopTrue (test := live) (by simp [s,st,live,hx]) step rest
      refine ⟨1+1+1+n,by simp at hn ⊢ <;> omega,?_⟩
      by_cases e : x=y <;> simp [scan,s,flag,List.reverse_cons,List.append_assoc,e] at l ⊢ <;> exact l

private def finish (_ : Reg → Option Sym) : Reg → StackAct Sym
  | .pool | .demand => .pop | .backup => .push .nil | .mismatch => .keep

private def rewind : StackProg Reg Sym := .branch (fun h => (h mismatch).isSome)
  (transferProg backup (fun j => decide (j=demand))) (transferProg backup (fun _ => false))

def row : StackProg Reg Sym := .seq scan (.seq (.act finish) (.seq rewind (popProg mismatch)))

/-- Consume the next available ballot. A matching requested ballot is consumed;
a mismatch restores its complete code, so later pool entries can still match it. -/
theorem row_run (a b : List Sym) (ha : Sym.nil ∉ a) (hb : Sym.nil ∉ b) (p d : List Sym) :
    ∃ n ≤ 7*(a.length+b.length)+15, row.Exec (st (a ++ .nil::p) (b ++ .nil::d) [] false)
      (st p (if a=b then d else b ++ .nil::d) [] false) n := by
  obtain ⟨n,hn,r⟩ := scan_run a b ha hb p d [] false
  simp only [List.append_nil,Bool.false_or] at r
  let flag := decide (a≠b)
  let s := st (.nil::p) (.nil::d) b.reverse flag
  let t := st p d (.nil :: b.reverse) flag
  have f : (StackProg.act finish).Exec s t 1 := by
    convert StackProg.Exec.act _ _ using 1
    funext j; cases j <;> rfl
  let u := st p (if a=b then d else b ++ .nil::d) [] flag
  have re : rewind.Exec t u (1+(3*(b.length+1)+1)) := by
    by_cases h : a=b
    · have tr := stack_transfer backup (fun _ : Reg => false) t
      have eq : transferStore backup (fun _ => false) t=u := by
        funext j; cases j <;> simp [transferStore,t,u,st,flag,h]
      rw [eq] at tr
      apply StackProg.Exec.branchFalse (by simp [t,st,flag,h])
      simpa [t,st] using tr
    · have tr := stack_transfer backup (fun j : Reg => decide (j=demand)) t
      have eq : transferStore backup (fun j => decide (j=demand)) t=u := by
        funext j; cases j <;> simp [transferStore,t,u,st,flag,h,List.reverse_cons,List.append_assoc]
      rw [eq] at tr
      apply StackProg.Exec.branchTrue (by simp [t,st,flag,h])
      simpa [t,st] using tr
  have pop := (stack_basic_macros mismatch u).2.1
  have e : Function.update u mismatch (u mismatch).tail = st p (if a=b then d else b ++ .nil::d) [] false := by
    funext j; cases j <;> simp [u,st,flag] <;> split <;> rfl
  rw [e] at pop
  exact ⟨_,by omega,StackProg.Exec.seq r (.seq f (.seq re pop))⟩

end VHC.BallotMatch


namespace VHC.Parse

/-- A prefix parser consumes one codeword and returns the unconsumed suffix. -/
structure Parser (α : Type) [Code α] where
  read : List Sym → Option (α × List Sym)
  spec : ∀ s x t, read s = some (x,t) ↔ s = Code.code x ++ t

def natRead : List Sym → Option (ℕ × List Sym)
  | .stop :: t => some (0,t)
  | .one :: s => (natRead s).map fun p => (p.1 + 1,p.2)
  | _ => none

private theorem natCodeSucc (n : ℕ) :
    Code.code (n+1) = Sym.one :: Code.code n := by
  change (List.replicate (n+1) Sym.one ++ [Sym.stop]) = _
  rw [List.replicate_succ]
  rfl

@[simp] private theorem codeZero : Code.code (0 : ℕ) = [Sym.stop] := rfl

@[simp] private theorem codeNil {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl

def natParser : Parser ℕ where
  read := natRead
  spec := by
    intro s
    induction s with
    | nil => intro n t; cases n <;> simp [natRead,natCodeSucc]
    | cons a s ih =>
      intro n t
      cases a <;> cases n <;>
        simp [natRead,natCodeSucc,Option.map_eq_some_iff,Prod.exists,ih]

def prodParser {α β : Type} [Code α] [Code β] (p : Parser α) (q : Parser β) :
    Parser (α × β) where
  read s := do
    let (a,t) ← p.read s
    let (b,u) ← q.read t
    return ((a,b),u)
  spec := by
    rintro s ⟨a,b⟩ u
    change _ ↔ s = (Code.code a ++ Code.code b) ++ u
    simp [Option.bind_eq_some_iff, Prod.exists, p.spec, q.spec,List.append_assoc]

/-- Fuel counts available list constructors, one input symbol per constructor. -/
def listRead {α : Type} [Code α] (p : Parser α) :
    ℕ → List Sym → Option (List α × List Sym)
  | 0, _ => none
  | _+1, .nil :: t => some ([],t)
  | n+1, .cons :: s => do
    let (x,t) ← p.read s
    let (xs,u) ← listRead p n t
    return (x::xs,u)
  | _+1, _ => none

private theorem listCodeCons {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]
  rfl

private theorem listSpec {α : Type} [Code α] (p : Parser α) (fuel : ℕ) :
    ∀ s : List Sym, s.length < fuel → ∀ xs t,
      listRead p fuel s = some (xs,t) ↔ s = Code.code xs ++ t := by
  induction fuel with
  | zero => simp
  | succ n ih =>
    intro s h xs t
    cases s with
    | nil => cases xs <;> simp [listRead,listCodeCons]
    | cons a s =>
      cases a <;> cases xs <;> simp [listRead,listCodeCons,Option.bind_eq_some_iff,Prod.exists,p.spec]
      rename_i x xs
      constructor
      · rintro ⟨u,rfl,hu⟩
        have hl : u.length < n := by simp at h <;> omega
        rw [(ih u hl _ _).mp hu]
      · rintro rfl
        refine ⟨_,rfl,?_⟩
        apply (ih _ (by simp at h ⊢ <;> omega) _ _).mpr
        rfl

def listParser {α : Type} [Code α] (p : Parser α) : Parser (List α) where
  read s := listRead p (s.length+1) s
  spec s := listSpec p _ s (by omega)

/-- Accept only complete codes, rejecting trailing junk. -/
def decode {α : Type} [Code α] (p : Parser α) (s : List Sym) : Option α :=
  match p.read s with
  | some (a,[]) => some a
  | _ => none

theorem decode_spec {α : Type} [Code α] (p : Parser α) (s : List Sym) (a : α) :
    decode p s = some a ↔ s = Code.code a := by
  have h := p.spec s a []
  simp only [List.append_nil] at h
  rw [← h]
  unfold decode
  cases e : p.read s with
  | none => simp
  | some v => obtain ⟨x,t⟩ := v; cases t <;> simp

/-- A total implementation of a map on encoded instances. -/
def liftCode {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) : List Sym :=
  ((decode p s).map fun x => Code.code (f x)).getD []

theorem lift_valid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β) (x : α) :
    liftCode p f (Code.code x) = Code.code (f x) := by
  simp [liftCode,(decode_spec p _ x).mpr rfl]

theorem lift_invalid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) (h : ¬ ∃ x : α, s = Code.code x) : liftCode p f s = [] := by
  cases e : decode p s with
  | none => simp [liftCode,e]
  | some x => exact (h ⟨x,(decode_spec p s x).mp e⟩).elim

theorem encoded_reduction_iff {α β : Type} [Code α] [Code β]
    (p : Parser α) (g : α → β) :
    (∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x) = Code.code (g x)) ∧
      (∀ s, (¬ ∃ x : α, s = Code.code x) → f s = [])) ↔
        CookPvsNP.PolyTimeComputable (liftCode p g) := by
  constructor
  · rintro ⟨f,hp,hv,hi⟩
    have he : f = liftCode p g := by
      funext s
      by_cases h : ∃ x : α, s = Code.code x
      · obtain ⟨x,rfl⟩ := h
        rw [hv,lift_valid]
      · rw [hi s h,lift_invalid _ _ _ h]
    exact he ▸ hp
  · intro hp
    exact ⟨_,hp,lift_valid p g,lift_invalid p g⟩

def memberAddParser : Parser (List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :=
  let ns := listParser natParser
  let edge := prodParser natParser natParser
  prodParser ns (prodParser ns (prodParser (listParser edge) edge))

end VHC.Parse


namespace VHC.StackFrame
open CookPvsNP
variable {L K A : Type}

/-- Run a stack program on the right register bank, preserving the left bank. -/
def right : StackProg K A → StackProg (L ⊕ K) A
  | .act f => .act fun h => Sum.elim (fun _ => .keep) (f (fun k => h (.inr k)))
  | .seq p q => .seq (right p) (right q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inr k))) (right p) (right q)
  | .loop c p => .loop (fun h => c (fun k => h (.inr k))) (right p)

theorem right_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (right p).Exec (Sum.elim bank s) (Sum.elim bank t) n := by
  induction run with
  | act f s =>
    let g := fun (h : L ⊕ K → Option A) => Sum.elim (fun _ : L => StackAct.keep) (f (fun k => h (.inr k)))
    change (StackProg.act g).Exec (Sum.elim bank s) (Sum.elim bank (StackProg.applyAct f s)) 1
    convert StackProg.Exec.act g (Sum.elim bank s) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

/-- Run a stack program on the left register bank, preserving the left bank. -/
def left : StackProg K A → StackProg (K ⊕ L) A
  | .act f => .act fun h => Sum.elim (f (fun k => h (.inl k))) (fun _ => .keep)
  | .seq p q => .seq (left p) (left q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inl k))) (left p) (left q)
  | .loop c p => .loop (fun h => c (fun k => h (.inl k))) (left p)

theorem left_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (left p).Exec (Sum.elim s bank) (Sum.elim t bank) n := by
  induction run with
  | act f s =>
    let g := fun (h : K ⊕ L → Option A) => Sum.elim (f (fun k => h (.inl k))) (fun _ : L => StackAct.keep)
    change (StackProg.act g).Exec (Sum.elim s bank) (Sum.elim (StackProg.applyAct f s) bank) 1
    convert StackProg.Exec.act g (Sum.elim s bank) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (h : p.Exec s t n) : ∀ {u m}, p.Exec s u m → t = u := by
  induction h with
  | act => intro u m hu; cases hu; rfl
  | seq _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | seq h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | branchTrue test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue _ h => exact ih h
    | branchFalse bad _ => simp_all
  | branchFalse test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue bad _ => simp_all
    | branchFalse _ h => exact ih h
  | loopFalse test =>
    intro u m hu
    cases hu with
    | loopFalse => rfl
    | loopTrue bad _ _ => simp_all
  | loopTrue test _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | loopFalse bad => simp_all
    | loopTrue _ h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂

end VHC.StackFrame


namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan


namespace VHC.StackGuard
open CookPvsNP
variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Bank (Q : Type) := Option Q
abbrev Key (Q K : Type) := Bank Q ⊕ K
private abbrev rev : Key Q K := .inl none
private abbrev mark (q : Q) : Key Q K := .inl (some q)

private def bank (q : Q) (r : List Sym) : Bank Q → List Sym
  | none => r
  | some j => if j = q then [.one] else []

private def config (i : K) (q : Q) (r s : List Sym) : Key Q K → List Sym :=
  Sum.elim (bank q r) (fun j => if j = i then s else [])

private noncomputable def advance (D : DFA Sym Q) (i : K) (h : Key Q K → Option Sym) :
    Key Q K → StackAct Sym := by
  classical
  exact fun j => match j with
    | .inr x => if x = i then .pop else .keep
    | .inl none => match h (.inr i) with | some a => .push a | none => .keep
    | .inl (some t) =>
      if ∃ q a, h (mark q) = some .one ∧ h (.inr i) = some a ∧ D.step q a = t then
        if (h (mark t)).isSome then .keep else .push .one
      else .pop

private theorem advance_exec (D : DFA Sym Q) (i : K) (q : Q) (a : Sym) (s r : List Sym) :
    (StackProg.act (advance D i)).Exec (config i q r (a::s)) (config i (D.step q a) (a::r) s) 1 := by
  classical
  convert StackProg.Exec.act (advance D i) (config i q r (a::s)) using 1
  funext j
  rcases j with (_ | t) | x
  · simp [StackProg.applyAct,advance,config,bank,StackAct.apply]
  · have transition : (∃ q' a', ((config i q r (a::s)) (mark q')).head? = some .one ∧
        ((config i q r (a::s)) (.inr i)).head? = some a' ∧ D.step q' a' = t) ↔ D.step q a = t := by
      simp [config,bank,mark,apply_ite]
    simp only [StackProg.applyAct,advance,transition]
    by_cases new : D.step q a = t
    · rw [if_pos new]
      subst t
      by_cases old : D.step q a = q <;> simp [config,bank,mark,StackAct.apply,old]
    · rw [if_neg new]
      by_cases old : t = q <;> simp only [config,bank,Sum.elim_inl,if_neg (Ne.symm new),StackAct.apply] <;> simp [old]
  · by_cases h : x = i <;> simp [StackProg.applyAct,config,advance,h,StackAct.apply]

private noncomputable def scan (D : DFA Sym Q) (i : K) : StackProg (Key Q K) Sym :=
  .loop (fun h => (h (.inr i)).isSome) (.act (advance D i))

private theorem scan_exec (D : DFA Sym Q) (i : K) (s : List Sym) (q : Q) (r : List Sym) :
    (scan D i).Exec (config i q r s) (config i (D.evalFrom q s) (s.reverse ++ r) []) (3*s.length+1) := by
  induction s generalizing q r with
  | nil =>
    simpa [scan] using (StackProg.Exec.loopFalse (p := .act (advance D i))
      (test := fun h => (h (.inr i)).isSome) (s := config i q r []) (by simp [config]))
  | cons a s ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : Key Q K → Option Sym => (h (.inr i)).isSome)
      (by simp [config]) (advance_exec D i q a s r) (ih (D.step q a) (a::r))
    simpa [scan,DFA.evalFrom_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h



private noncomputable def accepts (D : DFA Sym Q) (h : Key Q K → Option Sym) : Bool := by
  classical
  exact decide (∃ q ∈ D.accept, h (mark q) = some .one)

private noncomputable def wrapper (D : DFA Sym Q) (i : K) (p : StackProg K Sym) :
    StackProg (Key Q K) Sym :=
  .seq (pushProg (mark D.start) .one) <| .seq (scan D i) <|
    .seq (transferProg rev (fun j => decide (j = .inr i))) <|
    .branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))

private def start (i : K) (w : List Sym) (j : K) := if j = i then w else []

/-- A polynomial source clock is required only on the DFA language.
The compiled Cook machine halts on all strings and returns the empty word
outside that language. -/
theorem guarded_polytime [Fintype K] [Fintype Q] (D : DFA Sym Q) (i o : K) (hio : o ≠ i)
    (p : StackProg K Sym) (f : List Sym → List Sym) (C d : ℕ)
    (spec : ∀ w ∈ D.accepts, ∃ t n, p.Exec (start i w) t n ∧ t o = f w ∧
      n ≤ C*(w.length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ w ∈ D.accepts, g w = f w) ∧ (∀ w ∉ D.accepts, g w = []) := by
  classical
  let g := fun w => if w ∈ D.accepts then f w else []
  refine ⟨g,?_,fun w hw => if_pos hw,fun w hw => if_neg hw⟩
  obtain ⟨e,he⟩ := polynomial_absorb (C+6) (d+1) 10
  apply stack_program_polytime (wrapper D i p) (.inr i) (.inr o) g e
  intro w
  let init := fun j : Key Q K => if j = .inr i then w else []
  let q := D.evalFrom D.start w
  let bank' := bank q []
  let ready := config i q [] w
  have prep := (stack_basic_macros (mark D.start) init).1 Sym.one
  have ep : Function.update init (mark D.start) (.one :: init (mark D.start)) =
      config i D.start [] w := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · by_cases h : j = D.start <;> simp [config,bank,init,mark,Function.update,h]
    · simp [config,init,mark,Function.update]
  rw [ep] at prep
  have sc := scan_exec D i w D.start []
  simp only [List.append_nil] at sc
  let mid := config i q w.reverse []
  have tr := stack_transfer rev (fun j : Key Q K => decide (j = .inr i)) mid
  have et : transferStore rev (fun j : Key Q K => decide (j = .inr i)) mid = ready := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [mid,ready,config,bank,transferStore,rev,h]
  rw [et,show (mid rev).length = w.length by simp [mid,config,rev,bank]] at tr
  have acc : accepts D (fun j => (ready j).head?) = true ↔ w ∈ D.accepts := by
    change _ ↔ q ∈ D.accept
    simp [accepts,ready,config,bank,mark,apply_ite]
  have pow1 : w.length+1 ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ d+1)
  have powd := Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : d ≤ d+1)
  have bound (n : ℕ) (hn : n ≤ C*(w.length+1)^d+1) :
      1+1+(3*w.length+1+1+(3*w.length+1+1+(1+n))) ≤ w.length^e+e := by
    apply le_trans _ (he w.length)
    have hm := Nat.mul_le_mul_left C powd
    rw [Nat.add_mul] <;> omega
  by_cases h : w ∈ D.accepts
  · obtain ⟨t,n,run,out,hn⟩ := spec w h
    have lifted := StackFrame.right_exec bank' run
    have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready (Sum.elim bank' t) (1+n) := .branchTrue (acc.mpr h) lifted
    exact ⟨_,_,bound n (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,out]⟩
  · have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready ready 2 := .branchFalse (by
          cases e : accepts D (fun j => (ready j).head?) with
          | false => rfl
          | true => exact False.elim (h (acc.mp e))) (StackProg.Exec.act _ ready)
    exact ⟨_,_,bound 1 (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,ready,config,hio]⟩

theorem compile_codes {α : Type} [Code α] [CodeScan.HasReader α] [Fintype K]
    (i o : K) (hio : o ≠ i) (p : StackProg K Sym) (out : α → List Sym) (C d : ℕ)
    (spec : ∀ x : α, ∃ t n, p.Exec (fun j => if j = i then Code.code x else []) t n ∧
      t o = out x ∧ n ≤ C*((Code.code x).length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x, g (Code.code x) = out x) ∧ (∀ w, (¬ ∃ x : α, w = Code.code x) → g w = []) := by
  classical
  let D := CodeScan.dfa (CodeScan.HasReader.reader (α := α))
  have mem (w : List Sym) : w ∈ D.accepts ↔ ∃ x : α, Code.code x = w := by
    rw [← CodeScan.dfa_codes]; rfl
  let f := fun w => if h : ∃ x : α, Code.code x = w then out h.choose else []
  have correct (x : α) : f (Code.code x) = out x := by
    have hx : ∃ y : α, Code.code y = Code.code x := ⟨x,rfl⟩
    simp only [f,dif_pos hx]
    obtain ⟨t,n,hr,ho,_⟩ := spec hx.choose
    obtain ⟨t',n',hr',ho',_⟩ := spec x
    rw [hx.choose_spec] at hr
    rw [← ho,← ho',StackFrame.final_unique hr hr']
  obtain ⟨g,hp,yes,no⟩ := guarded_polytime D i o hio p f C d (by
    intro w hw
    obtain ⟨x,rfl⟩ := (mem w).mp hw
    rw [correct]
    obtain ⟨t,n,run,ho,ht⟩ := spec x
    refine ⟨t,n,?_,ho,ht⟩
    convert run using 1
    funext j; by_cases h : j = i <;> simp [start,h])
  refine ⟨g,hp,fun x => (yes _ ((mem _).mpr ⟨x,rfl⟩)).trans (correct x),?_⟩
  intro w hw
  apply no w
  intro hc
  obtain ⟨x,hx⟩ := (mem w).mp hc
  exact hw ⟨x,hx.symm⟩

end VHC.StackGuard


namespace VHC.FlagLanguage
open CookPvsNP
private def finalOne : DFA Sym Bool where
  step := fun _ x => decide (x=Sym.one)
  start := false
  accept := {true}

/-- A total Cook transducer deciding a typed predicate by a one-symbol flag
decides the corresponding raw coded language, including on malformed inputs. -/
theorem in_P {α : Type} [Code α] (pred : α → Prop) (test : α → Bool)
    (correct : ∀ x, test x ↔ pred x)
    (code : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x, f (Code.code x)=[if test x then Sym.one else .stop]) ∧
      ∀ w, (¬∃ x : α, w=Code.code x) → f w=[]) : langOf pred ∈ P Sym := by
  obtain ⟨f,hf,yes,no⟩ := code
  apply mem_P_of_polyReducible _ finalOne.accepts _ (CookScan.dfa_in_P finalOne)
  refine ⟨f,hf,?_⟩
  intro w
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [yes,if_pos ((correct x).2 h)]
    exact rfl
  · intro h
    by_cases valid : ∃ x : α, w=Code.code x
    · obtain ⟨x,rfl⟩ := valid
      refine ⟨x,(correct x).1 ?_,rfl⟩
      rw [yes] at h
      cases e : test x
      · rw [e] at h; exact False.elim (Bool.noConfusion (show false=true from h))
      · rfl
    · rw [no _ valid] at h
      exact False.elim (Bool.noConfusion (show false=true from h))

end VHC.FlagLanguage


namespace VHC.ProfileSublist
open CookPvsNP BallotMatch BallotMatch.Reg

private def rowPrefix (v : List ℕ) := Sym.cons :: v.flatMap (fun x => Sym.cons :: Code.code x)
private theorem free (v : List ℕ) : Sym.nil ∉ rowPrefix v := by simp [rowPrefix,Code.code]
private theorem shape (v : List ℕ) (vs : List (List ℕ)) :
    Code.code (v::vs) = rowPrefix v ++ .nil :: Code.code vs := by simp [rowPrefix,Code.code,List.append_assoc]

private theorem inject (a b : List ℕ) : rowPrefix a=rowPrefix b ↔ a=b := by
  constructor
  · intro h
    have e : Code.code a=Code.code b := by
      change a.flatMap _ ++ [Sym.nil] = b.flatMap _ ++ [Sym.nil]
      rw [List.cons.inj h |>.2]
    let r := Parse.listParser Parse.natParser
    have l := (Parse.decode_spec r (Code.code a) a).2 rfl
    have k := (Parse.decode_spec r (Code.code a) b).2 e
    exact Option.some.inj (l.symm.trans k)
  · exact congrArg rowPrefix

private def loadAct (h : Reg → Option Sym) : Reg → StackAct Sym
  | .pool => .pop
  | .backup => match h pool with | some x => .push x | none => .keep
  | _ => .keep

private theorem load_one (x : Sym) (p b : List Sym) :
    (StackProg.act loadAct).Exec (st (x::p) [] b false) (st p [] (x::b) false) 1 := by
  convert StackProg.Exec.act _ _ using 1
  funext j; cases j <;> rfl

private def before (h : Reg → Option Sym) := decide (h pool ≠ some Sym.nil)
private def available (h : Reg → Option Sym) := decide (h pool=some Sym.cons)
private def loadRow : StackProg Reg Sym := .seq (.loop before (.act loadAct)) (.act loadAct)

private theorem load_row (a p b : List Sym) (h : Sym.nil ∉ a) :
    loadRow.Exec (st (a ++ .nil::p) [] b false) (st p [] (.nil :: (a.reverse ++ b)) false) (3*a.length+3) := by
  have aux (a : List Sym) (h : Sym.nil ∉ a) (b : List Sym) :
      (StackProg.loop before (.act loadAct)).Exec (st (a ++ .nil::p) [] b false)
        (st (.nil::p) [] (a.reverse++b) false) (3*a.length+1) := by
    induction a generalizing b with
    | nil => exact .loopFalse (by rfl)
    | cons x xs ih =>
      have hx : x≠.nil := by intro e; subst x; simp at h
      have l := StackProg.Exec.loopTrue (test := before) (by simp [before,st,hx])
        (load_one x (xs ++ .nil::p) b) (ih (fun e => h (List.mem_cons_of_mem _ e)) (x::b))
      simpa [List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using l
  exact StackProg.Exec.seq (aux a h b) (load_one .nil p (a.reverse++b))

private def load : StackProg Reg Sym :=
  .seq (.loop available loadRow) (.seq (.act loadAct) (transferProg backup (fun j => decide (j=demand))))

private theorem load_profile (A : List (List ℕ)) (p : List Sym) :
    ∃ n ≤ 10*(Code.code A).length+10, load.Exec (st (Code.code A ++ p) [] [] false)
      (st p (Code.code A) [] false) n := by
  let payload := fun xs : List (List ℕ) => xs.flatMap (fun a => rowPrefix a ++ [.nil])
  have enc (xs) : Code.code xs = payload xs ++ [.nil] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [shape,ih]; simp [payload,List.append_assoc]
  have aux (xs) (b : List Sym) : ∃ n ≤ 5*(payload xs).length+1, (StackProg.loop available loadRow).Exec
      (st (Code.code xs ++ p) [] b false) (st (.nil::p) [] ((payload xs).reverse++b) false) n := by
    induction xs generalizing b with
    | nil => exact ⟨1,by decide,.loopFalse (by rfl)⟩
    | cons a xs ih =>
      let q := rowPrefix a
      have r := load_row q (Code.code xs ++ p) b (free a)
      obtain ⟨n,hn,rest⟩ := ih (.nil::(q.reverse++b))
      have l := StackProg.Exec.loopTrue (test := available) (by rfl) r rest
      refine ⟨1+(3*q.length+3)+1+n,?_,?_⟩
      · change _ ≤ 5*((rowPrefix a++[Sym.nil])++payload xs).length+1
        simp only [List.length_append,List.length_singleton]; dsimp [q] <;> omega
      · rw [shape]; simpa [payload,q,List.reverse_append,List.append_assoc] using l
  obtain ⟨n,hn,r⟩ := aux A []
  simp only [List.append_nil] at r
  have l := load_one .nil p (payload A).reverse
  let s := st p [] (.nil::(payload A).reverse) false
  have tr := stack_transfer backup (fun j : Reg => decide (j=demand)) s
  have e : transferStore backup (fun j => decide (j=demand)) s = st p (Code.code A) [] false := by
    funext j; cases j <;> simp [transferStore,s,st,enc,List.reverse_cons]
  rw [e] at tr
  refine ⟨_,?_,StackProg.Exec.seq r (.seq l tr)⟩
  rw [enc]; simp [s,st] <;> omega

private def both (h : Reg → Option Sym) := decide (h pool=some Sym.cons ∧ h demand=some Sym.cons)
private def mark (h : Reg → Option Sym) : Reg → StackAct Sym
  | .mismatch => .push (if h demand=some .nil then .one else .stop)
  | _ => .keep

private theorem scan (P A : List (List ℕ)) (M : ℕ) (hm : (Code.code A).length≤M) :
    ∃ dest n, (StackProg.loop both row).Exec (st (Code.code P) (Code.code A) [] false) dest n ∧
      ((dest demand).head?=some .nil ↔ A.Sublist P) ∧ dest mismatch=[] ∧
      n≤(7*M+17)*P.length+7*(Code.code P).length+1 := by
  induction P generalizing A with
  | nil =>
    refine ⟨_,1,.loopFalse (by rfl),?_,rfl,by simp⟩
    cases A <;> simp [st,Code.code]
  | cons v vs ih =>
    cases A with
    | nil => exact ⟨_,1,.loopFalse (by rfl),by simp [st,Code.code],rfl,by omega⟩
    | cons a as =>
      have sl₁ := shape v vs
      have sl₂ := shape a as
      obtain ⟨k,hk,r⟩ := row_run (rowPrefix v) (rowPrefix a) (free _) (free _) (Code.code vs) (Code.code as)
      rw [← sl₁, ← sl₂] at r
      have lens := congrArg List.length sl₂
      simp only [List.length_append,List.length_cons] at lens
      have lp := congrArg List.length sl₁
      simp only [List.length_append,List.length_cons] at lp
      by_cases eq : v=a
      · subst v
        simp only [if_pos rfl] at r
        obtain ⟨t,n,rest,ans,fl,hn⟩ := ih as (by omega)
        have all := StackProg.Exec.loopTrue (test := both) (by rfl) r rest
        exact ⟨t,_,all,ans.trans List.cons_sublist_cons.symm,fl,by simp only [List.length_cons,Nat.mul_succ] <;> omega⟩
      · rw [if_neg (fun h => eq ((inject v a).1 h))] at r
        obtain ⟨t,n,rest,ans,fl,hn⟩ := ih (a::as) hm
        have all := StackProg.Exec.loopTrue (test := both) (by rfl) r rest
        refine ⟨t,_,all,ans.trans ?_,fl,by simp only [List.length_cons,Nat.mul_succ] <;> omega⟩
        rw [List.sublist_cons_iff]; simp [Ne.symm eq]

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List (List ℕ) × List (List ℕ), f (Code.code x)=[if x.1.Sublist x.2 then .one else .stop]) ∧
    ∀ w, (¬∃ x : List (List ℕ) × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes pool mismatch (by decide) (.seq load (.seq (.loop both row) (.act mark))) _ 45 2
  rintro ⟨A,P⟩
  let w := Code.code (A,P)
  let M := w.length+1
  have size : M=(Code.code A).length+(Code.code P).length+1 := by
    change (Code.code A ++ Code.code P).length+1=_; simp
  obtain ⟨k,hk,r⟩ := load_profile A (Code.code P)
  have ini : st (Code.code A ++ Code.code P) [] [] false = fun j => if j=pool then w else [] := by
    funext j; cases j <;> rfl
  rw [ini] at r
  obtain ⟨t,n,rest,ans,fl,hn⟩ := scan P A M (by omega)
  have f := StackProg.Exec.act mark t
  refine ⟨_,_,StackProg.Exec.seq r (.seq rest f),?_,?_⟩
  · simp [StackProg.applyAct,mark,StackAct.apply,fl,ans]
  · have len (xs : List (List ℕ)) : xs.length≤(Code.code xs).length := by
      induction xs with
      | nil => simp
      | cons a xs ih => rw [shape]; simp only [List.length_append,List.length_cons] <;> omega
    have bound := Nat.mul_le_mul_left (7*M+17) (show P.length≤M by have := len P <;> omega)
    rw [show (7*M+17)*M = 7*M^2+17*M by rw [Nat.add_mul,Nat.mul_assoc,← pow_two]] at bound
    have pos : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    change k+1+(n+1+1)≤45*M^2
    omega

theorem in_P : langOf (fun x : List (List ℕ) × List (List ℕ) => x.1.Sublist x.2) ∈ P Sym :=
  FlagLanguage.in_P _ (fun x => decide (x.1.Sublist x.2)) (by simp) (by simpa using polytime)

end VHC.ProfileSublist

open CookPvsNP VHC
theorem solution : langOf (fun x : List (List ℕ) × List (List ℕ) => x.1.Sublist x.2) ∈ CookPvsNP.P Sym := VHC.ProfileSublist.in_P
