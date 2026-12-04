-- Prove2me | solution 1 for VHC.YoungControl.clone_block_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T23:03:57.73313+00:00
-- url     : https://prove2.me/submissions/d0235f86-60cb-4aac-8342-162fbae2caa9

import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer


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
    rw [Nat.add_mul]; omega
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


namespace VHC.YoungControl.RotatedInterval
open CookPvsNP

inductive Cell where | count | high | tmp | output
  deriving DecidableEq
open Cell

instance : Fintype Cell where
  elems := {count,high,tmp,output}
  complete := by intro j; cases j <;> simp

def store (n hi : ℕ) (acc : List Sym) : Cell → List Sym
  | .count => Code.code n | .high => Code.code hi | .tmp => [] | .output => acc

def payload (xs : List ℕ) := xs.flatMap (fun a => Sym.cons :: Code.code a)
def interval (b n : ℕ) := (List.range n).map (b + ·)

private def decBoth (_ : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=count ∨ j=high then .pop else .keep

private def body : StackProg Cell Sym :=
  .seq (.act decBoth) (.seq (copyProg high output tmp) (pushProg output .cons))

private def test (h : Cell → Option Sym) := decide (h count = some .one)
def emit : StackProg Cell Sym := .loop test body

private theorem body_exec (n h : ℕ) (acc : List Sym) :
    body.Exec (store (n+1) (h+1) acc) (store n h (.cons :: (Code.code h ++ acc))) (6*h+13) := by
  have dec : (StackProg.act decBoth).Exec (store (n+1) (h+1) acc) (store n h acc) 1 := by
    convert StackProg.Exec.act decBoth (store (n+1) (h+1) acc) using 1
    funext j; cases j <;> simp [StackProg.applyAct,decBoth,StackAct.apply,store,Code.code,List.replicate_succ]
  have cp := stack_copy high output tmp (by decide) (by decide) (by decide) (store n h acc) rfl
  have e : Function.update (store n h acc) output (store n h acc high ++ store n h acc output) =
      store n h (Code.code h ++ acc) := by funext j; cases j <;> rfl
  rw [e] at cp
  have push := (stack_basic_macros output (store n h (Code.code h ++ acc))).1 Sym.cons
  have ep : Function.update (store n h (Code.code h ++ acc)) output (.cons :: (Code.code h ++ acc)) =
      store n h (.cons :: (Code.code h ++ acc)) := by funext j; cases j <;> rfl
  change (pushProg output Sym.cons).Exec _ (Function.update _ output (.cons :: (Code.code h ++ acc))) 1 at push
  rw [ep] at push
  have len : (store n h acc high).length = h+1 := by simp [store,Code.code]
  rw [len] at cp
  rw [show 6*h+13 = 1+1+(6*(h+1)+3+1+1) by omega]
  exact .seq dec (.seq cp push)

theorem emit_exec (b n : ℕ) (acc : List Sym) :
    ∃ t ≤ (6*(b+n)+15)*n+1, emit.Exec (store n (b+n) acc)
        (store 0 b (payload (interval b n) ++ acc)) t := by
  induction n generalizing acc with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    let next := Sym.cons :: (Code.code (b+n) ++ acc)
    obtain ⟨t,ht,run⟩ := ih next
    have r := StackProg.Exec.loopTrue (test := test)
      (show test (fun j => (store (n+1) (b+n+1) acc j).head?) = true by
        simp [test,store,Code.code,List.replicate_succ])
      (body_exec n (b+n) acc) run
    refine ⟨1+(6*(b+n)+13)+1+t,?_,?_⟩
    · have h := Nat.mul_le_mul_right n (show 6*(b+n)+15 ≤ 6*(b+(n+1))+15 by omega)
      rw [Nat.mul_succ]; omega
    · simpa [emit,next,interval,payload,List.range_succ,List.append_assoc,Nat.add_assoc] using r

theorem rotated (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) :
    cloneBlock N s c = interval (2+(c-2)*N+s) (N-s) ++ interval (2+(c-2)*N) s := by
  let b := 2+(c-2)*N
  have split : List.range N = List.range s ++ (List.range (N-s)).map (s + ·) := by
    simpa [Nat.add_sub_of_le hs] using (List.range_add (n := s) (m := N-s))
  rw [cloneBlock,if_neg (by omega),List.rotate_eq_drop_append_take (by simpa using hs),split]
  simp [interval,Function.comp_def,Nat.add_assoc]

private abbrev Reg := Bool ⊕ Cell

private def swap : Reg → Reg
  | .inl false => .inr count | .inl true => .inr high
  | .inr .count => .inl false | .inr .high => .inl true
  | .inr j => .inr j

private theorem swap_swap (j : Reg) : swap (swap j) = j := by
  rcases j with j | j <;> cases j <;> rfl

private def switched : StackProg Reg Sym → StackProg Reg Sym
  | .act f => .act (fun h j => f (h ∘ swap) (swap j))
  | .seq p q => .seq (switched p) (switched q)
  | .branch c p q => .branch (fun h => c (h ∘ swap)) (switched p) (switched q)
  | .loop c p => .loop (fun h => c (h ∘ swap)) (switched p)

private theorem switched_exec {p : StackProg Reg Sym} {s t : Reg → List Sym} {n : ℕ}
    (run : p.Exec s t n) : (switched p).Exec (s ∘ swap) (t ∘ swap) n := by
  induction run with
  | act f s =>
    unfold switched
    convert StackProg.Exec.act (fun h j => f (h ∘ swap) (swap j)) (s ∘ swap) using 1
    funext j
    simp [StackProg.applyAct,Function.comp_def,swap_swap]
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue (by simpa [Function.comp_def,swap_swap] using h) ih
  | branchFalse h _ ih => exact .branchFalse (by simpa [Function.comp_def,swap_swap] using h) ih
  | loopFalse h => exact .loopFalse (by simpa [Function.comp_def,swap_swap] using h)
  | loopTrue h _ _ ih jh => exact .loopTrue (by simpa [Function.comp_def,swap_swap] using h) ih jh

private def bank (n h : ℕ) (j : Bool) := if j then Code.code h else Code.code n

def blockMachine : StackProg (Bool ⊕ Cell) Sym :=
  .seq (StackFrame.right emit) (switched (StackFrame.right emit))

/-- With its two unary interval descriptors loaded, the same finite program emits
every cyclic block, leaving the supplied output suffix intact. -/
theorem block_exec (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) (acc : List Sym) :
    let b := 2+(c-2)*N
    ∃ t ≤ (6*(b+N)+15)*N+3, ∃ dst,
      blockMachine.Exec (Sum.elim (bank (N-s) (b+N)) (store s (b+s) acc)) dst t ∧
      dst (.inr output) = payload (cloneBlock N s c) ++ acc := by
  intro b
  let lo := payload (interval b s) ++ acc
  obtain ⟨t,ht,r⟩ := emit_exec b s acc
  obtain ⟨u,hu,q⟩ := emit_exec (b+s) (N-s) lo
  have L := StackFrame.right_exec (bank (N-s) (b+N)) r
  have R := switched_exec (StackFrame.right_exec (bank 0 b) q)
  have he : (Sum.elim (bank 0 b) (store (N-s) (b+s+(N-s)) lo) ∘ swap) =
      Sum.elim (bank (N-s) (b+N)) (store 0 b lo) := by
    have eq : b+s+(N-s) = b+N := by omega
    rw [eq]; funext j; rcases j with j | j <;> cases j <;> rfl
  rw [he] at R
  have run := StackProg.Exec.seq L R
  refine ⟨t+1+u,?_,_,run,?_⟩
  · have h := Nat.mul_le_mul_right s (show 6*(b+s)+15 ≤ 6*(b+N)+15 by omega)
    rw [show b+s+(N-s) = b+N by omega] at hu
    have eq : (6*(b+N)+15)*s + (6*(b+N)+15)*(N-s) = (6*(b+N)+15)*N := by
      rw [← Nat.mul_add,show s+(N-s)=N by omega]
    omega
  · rw [rotated N s c hs hc]
    simp [Function.comp_def,swap,store,payload,lo,b,List.append_assoc]

end VHC.YoungControl.RotatedInterval

namespace VHC.YoungControl.BlockDescriptor
open CookPvsNP
open RotatedInterval (Cell)

inductive Source where | label | width | serial
  deriving DecidableEq
open Source
instance : Fintype Source where
  elems := {label,width,serial}
  complete := by intro j; cases j <;> simp

abbrev Reg := Source ⊕ (Bool ⊕ Cell)
private abbrev lab : Reg := .inl label
private abbrev wid : Reg := .inl width
private abbrev ser : Reg := .inl serial
private abbrev upperCount : Reg := .inr (.inl false)
private abbrev upperHigh : Reg := .inr (.inl true)
private abbrev lowerCount : Reg := .inr (.inr .count)
private abbrev lowerHigh : Reg := .inr (.inr .high)
private abbrev tmp : Reg := .inr (.inr .tmp)
abbrev out : Reg := .inr (.inr .output)

def digits (n : ℕ) := List.replicate n Sym.one

def state (a N s u v l h : ℕ) (acc : List Sym) : Reg → List Sym
  | .inl .label => Code.code a | .inl .width => digits N | .inl .serial => Code.code s
  | .inr (.inl false) => Code.code u | .inr (.inl true) => Code.code v
  | .inr (.inr r) => RotatedInterval.store l h acc r

private def test (i : Reg) (hd : Reg → Option Sym) := decide (hd i = some .one)
private def multBody : StackProg Reg Sym :=
  .seq (popProg lab) (.seq (copyProg wid upperHigh tmp) (copyProg wid lowerHigh tmp))

private def mult := StackProg.loop (test lab) multBody

private theorem multiply (a N s u v l h : ℕ) (acc : List Sym) :
    mult.Exec (state a N s u v l h acc) (state 0 N s u (a*N+v) l (a*N+h) acc)
      ((12*N+11)*a+1) := by
  induction a generalizing v h with
  | zero => simpa [mult] using (StackProg.Exec.loopFalse (p := multBody) (test := test lab)
      (s := state 0 N s u v l h acc) (by rfl))
  | succ a ih =>
    let st := state (a+1) N s u v l h acc
    let z := state a N s u v l h acc
    let z' := state a N s u (N+v) l h acc
    have pop := (stack_basic_macros lab st).2.1
    have ep : Function.update st lab (st lab).tail = z := by
      funext j; rcases j with j|(j|j) <;> cases j <;> rfl
    rw [ep] at pop
    have cp := stack_copy wid upperHigh tmp (by decide) (by decide) (by decide) z rfl
    have cq := stack_copy wid lowerHigh tmp (by decide) (by decide) (by decide) z' rfl
    have ident (x : ℕ) : digits N ++ Code.code x = Code.code (N+x) := by
      simp only [digits,Code.code,List.replicate_add,List.append_assoc]
    have ec : Function.update z upperHigh (z wid ++ z upperHigh) = z' := by
      funext j; rcases j with j|(j|j) <;> cases j <;> first | rfl | exact ident v
    have ed : Function.update z' lowerHigh (z' wid ++ z' lowerHigh) =
        state a N s u (N+v) l (N+h) acc := by
      funext j; rcases j with j|(j|j) <;> cases j <;> first | rfl | exact ident h
    rw [ec] at cp; rw [ed] at cq
    have run := StackProg.Exec.loopTrue (test := test lab)
      (show test lab (fun j => (st j).head?) = true by simp [st,state,test,Code.code,List.replicate_succ])
      (StackProg.Exec.seq pop (.seq cp cq)) (ih (N+v) (N+h))
    have len : (z wid).length = N := by simp [z,state,digits]
    have len' : (z' wid).length = N := by simp [z',state,digits]
    rw [len,len'] at run
    rw [Nat.mul_succ,show (12*N+11)*a+(12*N+11)+1 =
      1+(1+1+( (6*N+3)+1+(6*N+3)))+1+((12*N+11)*a+1) by omega]
    simpa [mult,multBody,st,Nat.succ_mul,Nat.add_assoc] using run

private def advance (_ : Reg → Option Sym) (j : Reg) : StackAct Sym :=
  if j=wid then .pop else if j=upperCount ∨ j=upperHigh then .push .one else .keep

private def shift (_ : Reg → Option Sym) (j : Reg) : StackAct Sym :=
  if j=ser ∨ j=upperCount then .pop else if j=lowerCount ∨ j=lowerHigh then .push .one else .keep

private def widthLoop := StackProg.loop (test wid) (.act advance)
private def serialLoop := StackProg.loop (test ser) (.act shift)

private theorem width_run (N s u v l h : ℕ) (acc : List Sym) :
    widthLoop.Exec (state 0 N s u v l h acc) (state 0 0 s (u+N) (v+N) l h acc) (3*N+1) := by
  induction N generalizing u v with
  | zero => exact .loopFalse (by rfl)
  | succ N ih =>
    let st := state 0 (N+1) s u v l h acc
    have act : (StackProg.act advance).Exec st (state 0 N s (u+1) (v+1) l h acc) 1 := by
      convert StackProg.Exec.act advance st using 1
      funext j; rcases j with j | (j|j) <;> cases j <;>
        simp [StackProg.applyAct,StackAct.apply,advance,st,state,RotatedInterval.store,digits,Code.code,List.replicate_succ]
    have r := StackProg.Exec.loopTrue (test := test wid)
      (show test wid (fun j => (st j).head?) = true by simp [test,st,state,digits,List.replicate_succ])
      act (ih (u+1) (v+1))
    simpa [widthLoop,st,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

private theorem serial_run (s d v l h : ℕ) (acc : List Sym) :
    serialLoop.Exec (state 0 0 s (s+d) v l h acc) (state 0 0 0 d v (l+s) (h+s) acc) (3*s+1) := by
  induction s generalizing l h with
  | zero => simpa [serialLoop] using (StackProg.Exec.loopFalse (test := test ser) (p := .act shift)
      (s := state 0 0 0 d v l h acc) (by rfl))
  | succ s ih =>
    let st := state 0 0 (s+1) ((s+1)+d) v l h acc
    have act : (StackProg.act shift).Exec st (state 0 0 s (s+d) v (l+1) (h+1) acc) 1 := by
      convert StackProg.Exec.act shift st using 1
      funext j; rcases j with j | (j|j) <;> cases j <;>
        simp [StackProg.applyAct,StackAct.apply,shift,st,state,RotatedInterval.store,Code.code,Nat.succ_add,List.replicate_succ]
    have r := StackProg.Exec.loopTrue (test := test ser)
      (show test ser (fun j => (st j).head?) = true by simp [test,st,state,Code.code,List.replicate_succ])
      act (ih (l+1) (h+1))
    simpa [serialLoop,st,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

def machine : StackProg Reg Sym :=
  .seq mult (.seq widthLoop (.seq serialLoop (StackFrame.right RotatedInterval.blockMachine)))

theorem machine_exec (a N s : ℕ) (hs : s ≤ N) (acc : List Sym) :
    ∃ t ≤ (12*N+11)*a+3*N+3*s+(6*(2+a*N+N)+15)*N+9, ∃ dst,
      machine.Exec (state a N s 0 2 0 2 acc) dst t ∧
      dst out = RotatedInterval.payload (cloneBlock N s (a+2)) ++ acc := by
  let b := a*N+2
  have m := multiply a N s 0 2 0 2 acc
  have w := width_run N s 0 b 0 b acc
  have q := serial_run s (N-s) (b+N) 0 b acc
  simp only [Nat.zero_add,show s+(N-s)=N by omega] at w q
  obtain ⟨t,ht,dst,run,hout⟩ := RotatedInterval.block_exec N s (a+2) hs (by omega) acc
  simp only [Nat.add_sub_cancel] at ht run
  rw [show 2+a*N=b by dsimp [b]; omega] at run
  let source := fun j : Source => state 0 0 0 (N-s) (b+N) s (b+s) acc (.inl j)
  have lifted : (StackFrame.right RotatedInterval.blockMachine).Exec
      (state 0 0 0 (N-s) (b+N) s (b+s) acc) (Sum.elim source dst) t := by
    convert StackFrame.right_exec source run using 1
    funext j; rcases j with j|(j|j) <;> cases j <;> rfl
  have whole := StackProg.Exec.seq m (.seq w (.seq q lifted))
  exact ⟨_,by omega,_,whole,hout⟩

private def fixed (one : Bool) : StackProg Reg Sym :=
  if one then .seq (pushProg out .stop) (.seq (pushProg out .one) (pushProg out .cons))
  else .seq (pushProg out .stop) (pushProg out .cons)

def allBlocks : StackProg Reg Sym :=
  .branch (test lab) (.seq (popProg lab)
    (.branch (test lab) (.seq (popProg lab) machine) (fixed true))) (fixed false)

theorem all_exec (c N s : ℕ) (hs : s ≤ N) (acc : List Sym) :
    ∃ t ≤ (12*N+11)*c+3*N+3*s+(6*(2+c*N+N)+15)*N+15, ∃ dst,
      allBlocks.Exec (state c N s 0 2 0 2 acc) dst t ∧
      dst out = RotatedInterval.payload (cloneBlock N s c) ++ acc := by
  let st := fun n => state n N s 0 2 0 2 acc
  have pop (n : ℕ) : (popProg lab).Exec (st (n+1)) (st n) 1 := by
    convert (stack_basic_macros lab (st (n+1))).2.1 using 1
    funext j; rcases j with j|(j|j) <;> cases j <;> rfl
  have yes (n : ℕ) : test lab (fun j => (st (n+1) j).head?) = true := by
    simp [test,st,state,Code.code,List.replicate_succ]
  have no : test lab (fun j => (st 0 j).head?) = false := rfl
  let z := st 0
  let z' := Function.update z out (.stop :: acc)
  have m : (pushProg out Sym.stop).Exec z z' 1 := (stack_basic_macros out z).1 _
  have m0 := StackProg.Exec.seq m ((stack_basic_macros out z').1 Sym.cons)
  let z'' := Function.update z' out (.one :: z' out)
  have digit : (pushProg out Sym.one).Exec z' z'' 1 := (stack_basic_macros out z').1 _
  have m1 := StackProg.Exec.seq m (.seq digit ((stack_basic_macros out z'').1 Sym.cons))
  cases c with
  | zero =>
    exact ⟨4,by omega,_,.branchFalse no (show (fixed false).Exec _ _ 3 from m0),rfl⟩
  | succ c =>
    cases c with
    | zero =>
      have inner := StackProg.Exec.branchFalse (p := .seq (popProg lab) machine) no
        (show (fixed true).Exec _ _ 5 from m1)
      exact ⟨9,by omega,_,.branchTrue (yes 0) (.seq (pop 0) inner),rfl⟩
    | succ a =>
      obtain ⟨t,ht,dst,run,outcome⟩ := machine_exec a N s hs acc
      have r := StackProg.Exec.branchTrue (q := fixed false) (yes (a+1))
        (.seq (pop (a+1)) (.branchTrue (yes a) (.seq (pop a) run) (q := fixed true)))
      refine ⟨_,?_,_,r,outcome⟩
      have h1 := Nat.mul_le_mul_left (12*N+11) (show a ≤ a+1+1 by omega)
      have h2 := Nat.mul_le_mul_right N (show a ≤ a+1+1 by omega)
      have h3 := Nat.mul_le_mul_right N (show 6*(2+a*N+N)+15 ≤ 6*(2+(a+1+1)*N+N)+15 by omega)
      omega

end VHC.YoungControl.BlockDescriptor

namespace VHC.YoungControl.BlockCode
open CookPvsNP
open BlockDescriptor (Reg state allBlocks)
private abbrev Key := Unit ⊕ Reg
private abbrev inp : Key := .inl ()
private def cfg (w : List Sym) (c N s : ℕ) : Key → List Sym :=
  Sum.elim (fun _ => w) (state c N s 0 2 0 2 [.nil])

private def seed : StackProg Key Sym := .act fun _ j => match j with
  | .inr (.inl .width) | .inr (.inr (.inr .tmp)) | .inl _ => .keep
  | .inr (.inr (.inr .output)) => .push .nil
  | _ => .push .stop

private def bump : StackProg Key Sym := .act fun _ j => match j with
  | .inr (.inr (.inl true)) | .inr (.inr (.inr .high)) => .push .one
  | _ => .keep

private theorem seed_exec (w : List Sym) :
    (StackProg.seq seed (.seq bump bump)).Exec (fun j => if j=inp then w else []) (cfg w 0 0 0) 5 := by
  let ini := fun j : Key => if j=inp then w else []
  unfold seed bump
  apply StackProg.Exec.seq (m := 3) (StackProg.Exec.act _ ini)
  apply StackProg.Exec.seq (m := 1) (StackProg.Exec.act _ _)
  convert StackProg.Exec.act _ _ using 1
  funext j; rcases j with j|(j|(j|j)) <;> cases j <;> rfl

inductive Field where | candidate | rotation | remaining
private def fill (p : Field) (k c N s : ℕ) (w : List Sym) := match p with
  | .candidate => cfg w (c+k) N s
  | .rotation => cfg w c (N+k) (s+k)
  | .remaining => cfg w c (N+k) s

private def collect (p : Field) (_ : Key → Option Sym) (j : Key) : StackAct Sym := match j with
  | .inl _ => .pop
  | .inr (.inl .label) => match p with | .candidate => .push .one | _ => .keep
  | .inr (.inl .width) => match p with | .candidate => .keep | _ => .push .one
  | .inr (.inl .serial) => match p with | .rotation => .push .one | _ => .keep
  | _ => .keep

private def digit (h : Key → Option Sym) := decide (h inp = some .one)
private def readField (p : Field) : StackProg Key Sym :=
  .seq (.loop digit (.act (collect p))) (popProg inp)

private theorem field_run (p : Field) (n c N s : ℕ) (rest : List Sym) :
    (readField p).Exec (cfg (Code.code n ++ rest) c N s) (fill p n c N s rest) (3*n+3) := by
  have loop (m k : ℕ) :
      (StackProg.loop digit (.act (collect p))).Exec
        (fill p k c N s (Code.code m ++ rest)) (fill p (k+m) c N s (.stop :: rest)) (3*m+1) := by
    induction m generalizing k with
    | zero => cases p <;> exact .loopFalse (by rfl)
    | succ m ih =>
      let src := fill p k c N s (Code.code (m+1) ++ rest)
      have act : (StackProg.act (collect p)).Exec src (fill p (k+1) c N s (Code.code m ++ rest)) 1 := by
        convert StackProg.Exec.act (collect p) src using 1
        funext j; rcases j with j|(j|(j|j)) <;> cases j <;> cases p <;> rfl
      have yes : digit (fun j => (src j).head?) = true := by
        cases p <;> simp [src,fill,cfg,digit,Code.code,List.replicate_succ]
      have run := StackProg.Exec.loopTrue (test := digit) yes act (ih (k+1))
      simpa [src,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
  have sc := loop n 0
  simp only [Nat.zero_add] at sc
  have e : fill p 0 c N s (Code.code n ++ rest) = cfg (Code.code n ++ rest) c N s := by cases p <;> rfl
  rw [e] at sc
  have pop : (popProg inp).Exec (fill p n c N s (.stop :: rest)) (fill p n c N s rest) 1 := by
    convert (stack_basic_macros inp (fill p n c N s (.stop :: rest))).2.1 using 1
    funext j; cases p <;> rcases j with j|j <;> rfl
  exact .seq sc pop

private def machine : StackProg Key Sym :=
  .seq (.seq seed (.seq bump bump)) <| .seq (readField .candidate) <|
  .seq (readField .rotation) <| .seq (readField .remaining) (StackFrame.right allBlocks)

/-- A serial and the remaining width encode a rotation without a partial
input convention. Every serial appearing in the election has this form. -/
theorem polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × ℕ × ℕ, f (Code.code x) = Code.code (cloneBlock (x.2.1+x.2.2) x.2.1 x.1)) ∧
      ∀ w, (¬ ∃ x : ℕ × ℕ × ℕ, w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes inp (.inr BlockDescriptor.out) (by decide) machine _ 100 3
  rintro ⟨c,s,d⟩
  let w := Code.code (c,s,d)
  let N := s+d
  have m := seed_exec w
  have p := field_run .candidate c 0 0 0 (Code.code s ++ Code.code d)
  have q := field_run .rotation s c 0 0 (Code.code d)
  have r := field_run .remaining d c s s []
  simp only [fill,Nat.zero_add,List.append_nil] at p q r
  obtain ⟨t,ht,dst,run,out⟩ := BlockDescriptor.all_exec c N s (by dsimp [N]; omega) [Sym.nil]
  have f := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) run
  have all := StackProg.Exec.seq m (.seq p (.seq q (.seq r f)))
  refine ⟨_,_,all,out,?_⟩
  let L := w.length+1
  have len : L = c+s+d+4 := by simp [L,w,Code.code]; omega
  have sq : L ≤ L*L := by simpa using (Nat.mul_le_mul_left L (show 1 ≤ L by omega))
  have cube : L*L ≤ L*L*L := by simpa using (Nat.mul_le_mul_left (L*L) (show 1 ≤ L by omega))
  have cn := Nat.mul_le_mul (show c ≤ L by omega) (show N ≤ L by dsimp [N]; omega)
  have k := Nat.mul_le_mul (show 12*N+11 ≤ 23*L by dsimp [N]; omega) (show c ≤ L by omega)
  have b := Nat.mul_le_mul (show 6*(2+c*N+N)+15 ≤ 39*(L*L) by dsimp [N] at *; omega)
    (show N ≤ L by dsimp [N]; omega)
  change 5+1+(3*c+3+1+(3*s+3+1+(3*d+3+1+t))) ≤ 100*L^3
  rw [Nat.mul_assoc] at k b
  rw [show L^3=L*L*L by simp [pow_succ]]
  dsimp [N] at ht k b
  omega

end VHC.YoungControl.BlockCode
open CookPvsNP VHC VHC.YoungControl
theorem solution :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × ℕ × ℕ, f (Code.code x) = Code.code (cloneBlock (x.2.1+x.2.2) x.2.1 x.1)) ∧
      ∀ w, (¬ ∃ x : ℕ × ℕ × ℕ, w = Code.code x) → f w = [] := BlockCode.polytime
