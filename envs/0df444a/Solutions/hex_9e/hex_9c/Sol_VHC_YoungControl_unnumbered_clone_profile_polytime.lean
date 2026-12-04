-- Prove2me | solution 1 for VHC.YoungControl.unnumbered_clone_profile_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T01:28:11.488429+00:00
-- url     : https://prove2.me/submissions/793ee286-413e-40e3-a3b3-7ba9a5738d04

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_bc.hex_15.Thm_VHC_YoungControl_clone_profile_encoding_polytime
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
namespace VHC.YoungControl.RotatedInterval
def payload (xs : List ℕ) := xs.flatMap (fun a => Sym.cons :: Code.code a)
end VHC.YoungControl.RotatedInterval
namespace VHC.YoungControl.ProfileRows
abbrev Descriptor := ℕ × ℕ × List ℕ
def expand (x : Descriptor) := x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)
end VHC.YoungControl.ProfileRows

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

namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

def regs (i scratch o : K) (base : K → List Sym) (s t r : List Sym) (k : K) :=
  if k = i then s else if k = scratch then t else if k = o then r else base k

def move (i scratch : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = scratch then
    match h i with | some x => .push x | none => .keep
  else .keep

def before (i : K) (d : Sym) (h : K → Option Sym) := (h i).isSome && decide (h i ≠ some d)

def cut (i scratch o : K) (d : Sym) : StackProg K Sym :=
  .seq (.loop (before i d) (.act (move i scratch)))
    (.seq (.act (move i scratch)) (transferProg scratch (fun k => decide (k = o))))

private theorem move_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (a : Sym) (s t r : List Sym) :
    (StackProg.act (move i j)).Exec (regs i j o base (a::s) t r) (regs i j o base s (a::t) r) 1 := by
  have h := StackProg.Exec.act (move i j) (regs i j o base (a::s) t r)
  convert h using 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [StackProg.applyAct,regs,move,StackAct.apply]

private theorem loop_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (s t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base (w ++ d :: s) t r) (regs i j o base (d::s) (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base (d::s) t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a (w ++ d::s) t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Detach the first delimiter-terminated field, including its delimiter, and
prefix it in forward order to the output stack. The scratch stack is cleared. -/
theorem cut_exec (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (base : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s r : List Sym) :
    (cut i j o d).Exec (regs i j o base (w ++ d::s) [] r)
      (regs i j o base s [] (w ++ d::r)) (6*w.length+8) := by
  have h := loop_exec i j o hij base d w hd s [] r
  simp only [List.append_nil] at h
  have p := move_exec i j o hij base d s w.reverse r
  let src := regs i j o base s (d::w.reverse) r
  have tr := stack_transfer j (fun k => decide (k=o)) src
  have res : transferStore j (fun k => decide (k=o)) src = regs i j o base s [] (w ++ d::r) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = o <;>
      simp_all [transferStore,regs,src,Ne.symm hij,List.append_assoc]
  rw [res] at tr
  have len : (src j).length = w.length+1 := by simp [src,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq h (StackProg.Exec.seq p tr)
  rw [show 6*w.length+8 = 3*w.length+1+1+(1+1+(3*(w.length+1)+1)) by omega]
  exact run

/-- Framed specification for composing extractions in an arbitrary store. -/
theorem cut_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s : List Sym)
    (hi : st i = w ++ d :: s) (hj : st j = []) :
    (cut i j o d).Exec st
      (Function.update (Function.update st i s) o (w ++ d :: st o)) (6*w.length+8) := by
  have h := cut_exec i j o hij hio hjo st d w hd s (st o)
  have e : regs i j o st (w ++ d :: s) [] (st o) = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs]
  rw [e] at h
  convert h using 1
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
    simp_all [regs,Function.update]

private theorem loop_missing (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base w t r) (regs i j o base [] (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base [] t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a w t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Without a delimiter the field extractor drains the whole input, with the
same linear bound. This covers malformed words in the Cook clock. -/
theorem missing_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (hd : d ∉ st i) (hj : st j = []) :
    (cut i j o d).Exec st (Function.update (Function.update st i []) o (st i ++ st o))
      (6*(st i).length+5) := by
  let w := st i
  let r := st o
  have scan := loop_missing i j o hij st d w hd [] r
  simp only [List.append_nil] at scan
  let mid := regs i j o st [] w.reverse r
  have nop : (StackProg.act (move i j)).Exec mid mid 1 := by
    convert StackProg.Exec.act (move i j) mid using 1
    funext k
    by_cases hi : k = i <;> by_cases h : k = j <;>
      simp_all [mid,regs,StackProg.applyAct,move,StackAct.apply]
  have tr := stack_transfer j (fun k => decide (k=o)) mid
  have len : (mid j).length = w.length := by simp [mid,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq scan (StackProg.Exec.seq nop tr)
  have init : regs i j o st w [] r = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs,w,r]
  have fin : transferStore j (fun k => decide (k=o)) mid =
      Function.update (Function.update st i []) o (w ++ st o) := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
      simp_all [transferStore,mid,regs,w,r,Function.update,Ne.symm hij]
  rw [init,fin] at run
  change (cut i j o d).Exec _ _ (6*w.length+5)
  rw [show 6*w.length+5 = 3*w.length+1+1+(1+1+(3*w.length+1)) by omega]
  exact run

end VHC.CutField

namespace VHC.StackReset
open CookPvsNP
variable {K A : Type}

theorem stack_length {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (j : K) : (t j).length ≤ (s j).length+n := by
  induction run with
  | act f s =>
    unfold StackProg.applyAct
    cases f (fun k => (s k).head?) j <;> simp [StackAct.apply] <;> omega
  | seq _ _ ih jh => omega
  | branchTrue _ _ ih => omega
  | branchFalse _ _ ih => omega
  | loopFalse _ => omega
  | loopTrue _ _ _ ih jh => omega

variable [Fintype K] [DecidableEq K]
private noncomputable def more (o : K) (h : K → Option A) : Bool := by
  classical exact decide (∃ j, j ≠ o ∧ (h j).isSome)
private def discard (o : K) (_ : K → Option A) (j : K) : StackAct A :=
  if j=o then .keep else .pop
noncomputable def reset (o : K) : StackProg K A := .loop (more o) (.act (discard o))
def saved (o : K) (acc : List A) (j : K) := if j=o then acc else []

theorem reset_exec (o : K) (m : ℕ) (s : K → List A) (h : ∀ j, j ≠ o → (s j).length ≤ m) :
    ∃ t ≤ 3*m+1, (reset o).Exec s (saved o (s o)) t := by
  classical
  induction m generalizing s with
  | zero =>
    have empty (j) (hj : j ≠ o) : s j = [] := List.length_eq_zero_iff.mp (by have := h j hj <;> omega)
    have e : s = saved o (s o) := by funext j; by_cases hj : j=o <;> simp_all [saved]
    have idle : ¬ ∃ j, j ≠ o ∧ ((s j).head?).isSome := by
      rintro ⟨j,hj,hactive⟩
      simp [empty j hj] at hactive
    exact ⟨1,by omega,by rw [← e]; exact .loopFalse (by simpa [more] using idle)⟩
  | succ m ih =>
    by_cases active : ∃ j, j ≠ o ∧ ((s j).head?).isSome
    · let next := StackProg.applyAct (discard o) s
      have keep : next o = s o := by simp [next,StackProg.applyAct,discard,StackAct.apply]
      have bound (j) (hj : j ≠ o) : (next j).length ≤ m := by
        have := h j hj
        simp [next,StackProg.applyAct,discard,hj,StackAct.apply] <;> omega
      obtain ⟨n,hn,q⟩ := ih next bound
      rw [keep] at q
      exact ⟨1+1+1+n,by omega,.loopTrue (by simpa [more] using active) (StackProg.Exec.act _ _) q⟩
    · have e : saved o (s o) = s := by
        funext j; by_cases hj : j=o
        · simp [saved,hj]
        · simp only [saved,if_neg hj]
          cases eq : s j with
          | nil => rfl
          | cons a l => exact False.elim (active ⟨j,hj,by simp [eq]⟩)
      rw [e]
      exact ⟨1,by omega,.loopFalse (by simpa [more] using active)⟩

/-- A transducer returning a suffix-extended output can be reused on the next
item with every work register empty. Cleanup time is independent of the output
stack's size. -/
theorem exec_then_reset (o : K) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (M : ℕ) (small : ∀ j, j ≠ o → (s j).length ≤ M) :
    ∃ k ≤ 4*n+3*M+2, (p.seq (reset o)).Exec s (saved o (t o)) k := by
  obtain ⟨k,hk,done⟩ := reset_exec o (M+n) t (fun j hj => (stack_length run j).trans (by have := small j hj <;> omega))
  exact ⟨n+1+k,by omega,.seq run done⟩

end VHC.StackReset

namespace VHC.YoungControl.ProfileRows

/-- Consecutive ballots in a voting pool get distinct serials, including
when this pool follows the registered voters. -/
def descriptors (N first : ℕ) (xs : List (List ℕ)) : List Descriptor :=
  xs.zipIdx.map (fun z => (first+z.2, N-(first+z.2), z.1))

theorem descriptors_expand (N first : ℕ) (xs : List (List ℕ)) (h : first+xs.length ≤ N) :
    (descriptors N first xs).map expand = cloneBallots N first xs := by
  apply List.ext_getElem
  · simp [descriptors,cloneBallots]
  · intro i ha hb
    have hi : i < xs.length := by simpa [descriptors] using ha
    have hs : first+i+(N-(first+i))=N := by omega
    simp [descriptors,cloneBallots,expand,hs]

end VHC.YoungControl.ProfileRows

namespace VHC.YoungControl.SerialHeader
open CookPvsNP

inductive Cell where | serial | residual | scratch | out
  deriving DecidableEq
open Cell
private def digits (n : ℕ) := List.replicate n Sym.one
def store (s d : ℕ) (acc : List Sym) : Cell → List Sym
  | .serial => digits s | .residual => digits d | .scratch => [] | .out => acc

private def copyField (i : Cell) := (copyProg (A := Sym) i out scratch).seq (pushProg out .stop)
private def advance (_ : Cell → Option Sym) : Cell → StackAct Sym
  | .serial => .push .one | .residual => .pop | _ => .keep

/-- Prefix the reversed encoding of a descriptor header to the output stream,
then advance the serial and decrease the residual width for the next voter. -/
def machine : StackProg Cell Sym :=
  .seq (pushProg out .cons) (.seq (copyField serial) (.seq (copyField Cell.residual) (.act advance)))

private theorem field_run (i : Cell) (h : i=serial ∨ i=Cell.residual) (s d : ℕ) (acc : List Sym) :
    (copyField i).Exec (store s d acc)
      (store s d ((Code.code (if i=serial then s else d)).reverse ++ acc))
      (6*(if i=serial then s else d)+5) := by
  have hi : i ≠ out := by rcases h with rfl|rfl <;> decide
  have hj : i ≠ scratch := by rcases h with rfl|rfl <;> decide
  have cp := stack_copy i out scratch hi hj (by decide) (store s d acc) rfl
  let n := if i=serial then s else d
  have key : store s d acc i = digits n := by rcases h with rfl|rfl <;> rfl
  rw [key] at cp
  have eq : Function.update (store s d acc) out (digits n ++ store s d acc out) =
      store s d (digits n ++ acc) := by funext k; cases k <;> rfl
  rw [eq] at cp
  have pu := (stack_basic_macros out (store s d (digits n ++ acc))).1 Sym.stop
  have e := StackProg.Exec.seq cp pu
  have finalEq : Function.update (store s d (digits n ++ acc)) out (.stop :: store s d (digits n ++ acc) out) =
      store s d ((Code.code n).reverse ++ acc) := by
    funext k; cases k <;> simp [store,Code.code,digits,Function.update,List.reverse_append]
  rw [finalEq] at e
  simpa [copyField,n,digits,Nat.add_assoc] using e

private theorem mark_run (s d : ℕ) (acc : List Sym) :
    (pushProg out Sym.cons).Exec (store s d acc) (store s d (Sym.cons::acc)) 1 := by
  have eq : Function.update (store s d acc) out (Sym.cons::acc) = store s d (Sym.cons::acc) := by
    funext k; cases k <;> rfl
  rw [← eq]
  exact (stack_basic_macros out (store s d acc)).1 Sym.cons

private theorem advance_run (s d : ℕ) (acc : List Sym) :
    (StackProg.act advance).Exec (store s d acc) (store (s+1) (d-1) acc) 1 := by
  have eq : StackProg.applyAct advance (store s d acc) = store (s+1) (d-1) acc := by
    funext k; cases k <;> cases d <;> rfl
  rw [← eq]
  exact StackProg.Exec.act advance (store s d acc)

theorem run (s d : ℕ) (acc : List Sym) :
    machine.Exec (store s d acc)
      (store (s+1) (d-1) ((Code.code d).reverse ++ (Code.code s).reverse ++ .cons :: acc))
      (6*s+6*d+15) := by
  rw [List.append_assoc,
    show 6*s+6*d+15 = 1+1+((6*s+5)+1+((6*d+5)+1+1)) by omega]
  apply StackProg.Exec.seq (mark_run s d acc)
  apply StackProg.Exec.seq (field_run serial (Or.inl rfl) s d (.cons :: acc))
  apply StackProg.Exec.seq (field_run Cell.residual (Or.inr rfl) s d ((Code.code s).reverse ++ .cons :: acc))
  exact advance_run s d ((Code.code d).reverse ++ ((Code.code s).reverse ++ .cons :: acc))

end VHC.YoungControl.SerialHeader

namespace VHC.YoungControl.SerialScan
open CookPvsNP
inductive Outer where | reader | tmp | buf
  deriving DecidableEq
open Outer
abbrev K := Outer ⊕ SerialHeader.Cell
private abbrev i : K := .inl reader
private abbrev j : K := .inl tmp
private abbrev b : K := .inl buf
private abbrev o : K := .inr .out
private def bank (w : List Sym) : Outer → List Sym
  | .reader => w | _ => []
def state (w : List Sym) (s d : ℕ) (acc : List Sym) : K → List Sym :=
  Sum.elim (bank w) (SerialHeader.store s d acc)
def step : StackProg K Sym :=
  .seq (StackFrame.right SerialHeader.machine) <| .seq (popProg i) <|
  .seq (CutField.cut i j b .nil) (transferProg b (fun k => decide (k=o)))

theorem step_exec (L : List ℕ) (s d : ℕ) (tail acc : List Sym) :
    ∃ n ≤ 10*(Code.code L).length+6*(s+d)+30,
      step.Exec (state (.cons :: (Code.code L ++ tail)) s d acc)
        (state tail (s+1) (d-1) ((Code.code (s,d,L)).reverse ++ .cons :: acc)) n := by
  let acc' := (Code.code d).reverse ++ (Code.code s).reverse ++ .cons :: acc
  have hdr := StackFrame.right_exec (bank (.cons :: (Code.code L ++ tail))) (SerialHeader.run s d acc)
  let st := state (Code.code L ++ tail) (s+1) (d-1) acc'
  let st0 := state (.cons :: (Code.code L ++ tail)) (s+1) (d-1) acc'
  have pop := (stack_basic_macros i st0).2.1
  have popEq : Function.update st0 i (st0 i).tail = st := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [popEq] at pop
  let w := RotatedInterval.payload L
  have shape : Code.code L = w ++ [Sym.nil] := rfl
  have free : Sym.nil ∉ w := by simp [w,RotatedInterval.payload,Code.code]
  have cut := CutField.cut_at i j b (by decide) (by decide) (by decide) st .nil w free tail
    (by simp [st,state,bank,i,shape,List.append_assoc]) rfl
  let u := Function.update (Function.update st i tail) b (w ++ Sym.nil :: st b)
  have tr := stack_transfer b (fun k => decide (k=o)) u
  have endEq : transferStore b (fun k => decide (k=o)) u =
      state tail (s+1) (d-1) ((Code.code (s,d,L)).reverse ++ .cons :: acc) := by
    funext k; rcases k with k|k
    · cases k <;> rfl
    · cases k <;> first | rfl | skip
      change (w ++ [Sym.nil]).reverse ++ acc' = _
      change (w ++ [Sym.nil]).reverse ++ acc' = (Code.code s ++ (Code.code d ++ Code.code L)).reverse ++ .cons :: acc
      simp only [acc',shape,List.reverse_append,List.append_assoc]
  rw [endEq] at tr
  have run := StackProg.Exec.seq hdr (.seq pop (.seq cut tr))
  refine ⟨_,?_,run⟩
  have hsize : (u b).length = w.length+1 := by change (w++[Sym.nil]).length=_; simp
  rw [hsize,shape]; simp [Nat.mul_add] <;> omega

def annotate (s d : ℕ) : List (List ℕ) → List ProfileRows.Descriptor
  | [] => []
  | l::ls => (s,d,l) :: annotate (s+1) (d-1) ls

private def payload (xs : List ProfileRows.Descriptor) :=
  xs.flatMap (fun x => Sym.cons :: Code.code x)

def scan : StackProg K Sym := .loop (fun h => decide (h i = some Sym.cons)) step

theorem scan_run (xs : List (List ℕ)) (s d M : ℕ) (acc : List Sym)
    (h : s+d+xs.length ≤ M) (lens : ∀ l ∈ xs, (Code.code l).length ≤ M) :
    ∃ n ≤ (16*M+32)*xs.length+1, scan.Exec (state (Code.code xs) s d acc)
      (state [.nil] (s+xs.length) (d-xs.length) ((payload (annotate s d xs)).reverse ++ acc)) n := by
  induction xs generalizing s d acc with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons x xs ih =>
    have shape : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
      simp [Code.code,List.append_assoc]
    obtain ⟨n,hn,one⟩ := step_exec x s d (Code.code xs) acc
    have hbound : s+d+(xs.length+1) ≤ M := h
    obtain ⟨k,hk,rest⟩ := ih (s+1) (d-1) ((Code.code (s,d,x)).reverse ++ .cons :: acc)
      (by omega) (fun l hl => lens l (List.mem_cons_of_mem _ hl))
    have run := StackProg.Exec.loopTrue (test := fun hd => decide (hd i = some Sym.cons))
      (show decide (((state (.cons :: (Code.code x ++ Code.code xs)) s d acc) i).head? = some Sym.cons) = true by rfl)
      one rest
    have lx := lens x (by simp)
    refine ⟨1+n+1+k,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · have ds : d-(x::xs).length = d-1-xs.length := by simp <;> omega
      have ss : s+(x::xs).length = s+1+xs.length := by simp <;> omega
      rw [ss,ds]
      simpa [scan,shape,payload,annotate,List.reverse_append,List.append_assoc] using run

end VHC.YoungControl.SerialScan

namespace VHC.YoungControl.SerialScan
open ProfileRows

private theorem length_annotate (s d : ℕ) (ls : List (List ℕ)) : (annotate s d ls).length = ls.length := by
  induction ls generalizing s d with
  | nil => rfl
  | cons x xs ih => simp [annotate,ih]

private theorem item (ls : List (List ℕ)) (s d i : ℕ) (h : i < ls.length) :
    (annotate s d ls)[i]'(by simpa [length_annotate] using h) = (s+i,d-i,ls[i]) := by
  induction ls generalizing i s d with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [annotate]
    | succ i =>
      have hi : i < xs.length := by simpa using h
      simpa [annotate,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.sub_sub] using ih (s+1) (d-1) i hi

theorem annotate_eq (s d : ℕ) (ls : List (List ℕ)) :
    annotate s d ls = descriptors (s+d) s ls := by
  apply List.ext_getElem
  · simp [length_annotate,descriptors]
  · intro i hi hj
    have h : i < ls.length := by simpa [length_annotate] using hi
    rw [item _ _ _ _ h]
    simp [descriptors] <;> omega

theorem expand_annotated (s d : ℕ) (ls : List (List ℕ)) (h : ls.length ≤ d) :
    (annotate s d ls).map expand = cloneBallots (s+d) s ls := by
  rw [annotate_eq,descriptors_expand _ _ _ (by omega)]

end VHC.YoungControl.SerialScan

namespace VHC.YoungControl.SerialCode
open CookPvsNP SerialScan
private abbrev inp : K := .inl .reader
private abbrev acc : K := .inr .out
private abbrev out : K := .inl .buf
private instance : Fintype SerialHeader.Cell where
  elems := {.serial,.residual,.scratch,.out}
  complete := by intro j; cases j <;> simp
private instance : Fintype SerialScan.Outer where
  elems := {.reader,.tmp,.buf}
  complete := by intro j; cases j <;> simp

private def consume (b : Bool) (_ : K → Option Sym) : K → StackAct Sym
  | .inl .reader => .pop
  | .inr .serial => if b then .push .one else .keep
  | .inr .residual => if b then .keep else .push .one
  | _ => .keep
private def digit (h : K → Option Sym) := decide (h inp = some Sym.one)
private def readNum (b : Bool) : StackProg K Sym :=
  .seq (.loop digit (.act (consume b))) (popProg inp)

private theorem read_exec (b : Bool) (m s d : ℕ) (tail : List Sym) :
    (readNum b).Exec (state (Code.code m ++ tail) s d [])
      (state tail (if b then s+m else s) (if b then d else d+m) []) (3*m+3) := by
  have lp (m s d : ℕ) : (StackProg.loop digit (.act (consume b))).Exec
      (state (Code.code m ++ tail) s d [])
      (state (.stop :: tail) (if b then s+m else s) (if b then d else d+m) []) (3*m+1) := by
    induction m generalizing s d with
    | zero => cases b <;> exact .loopFalse (by rfl)
    | succ m ih =>
      let src := state (Code.code (m+1) ++ tail) s d []
      have act : (StackProg.act (consume b)).Exec src
          (state (Code.code m ++ tail) (if b then s+1 else s) (if b then d else d+1) []) 1 := by
        convert StackProg.Exec.act _ src using 1
        funext j; rcases j with j|j <;> cases j <;> cases b <;> rfl
      have yes : digit (fun j => (src j).head?) = true := by rfl
      have e := StackProg.Exec.loopTrue yes act (ih (if b then s+1 else s) (if b then d else d+1))
      cases b <;> simpa [src,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  let S := if b then s+m else s
  let D := if b then d else d+m
  have pop : (popProg inp).Exec (state (.stop::tail) S D []) (state tail S D []) 1 := by
    convert (stack_basic_macros inp _).2.1 using 1
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  exact .seq (lp m s d) pop

private def machine : StackProg K Sym :=
  .seq (readNum true) <| .seq (readNum false) <| .seq scan <|
  .seq (pushProg out .nil) (transferProg acc (fun k => decide (k=out)))

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), f (Code.code x) = Code.code (annotate x.1 x.2.1 x.2.2)) ∧
    ∀ w, (¬ ∃ x : ℕ × ℕ × List (List ℕ), w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes inp out (by decide) machine _ 240 2
  rintro ⟨s,d,ls⟩
  let w := Code.code (s,d,ls)
  let M := w.length+1
  have len : M=s+d+(Code.code ls).length+3 := by
    change (Code.code s ++ (Code.code d ++ Code.code ls)).length+1=_
    simp only [List.length_append]
    have h (n : ℕ) : (Code.code n).length=n+1 := by simp [Code.code]
    rw [h,h] <;> omega
  have size (xs : List (List ℕ)) : xs.length ≤ (Code.code xs).length ∧
      ∀ l ∈ xs, (Code.code l).length ≤ (Code.code xs).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have eq : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro l hl; rcases hl with rfl|hl
        · omega
        · have := ih.2 l hl <;> omega
  have hl := (size ls).1
  have a := read_exec true s 0 0 (Code.code d ++ Code.code ls)
  have b := read_exec false d s 0 (Code.code ls)
  simp only [if_true,if_false,Nat.zero_add] at a b
  obtain ⟨n,hn,r⟩ := scan_run ls s d M [] (by omega) (fun l h => by have := (size ls).2 l h <;> omega)
  simp only [List.append_nil] at r
  let v := (annotate s d ls).flatMap (fun z => Sym.cons :: Code.code z)
  let t := state [.nil] (s+ls.length) (d-ls.length) v.reverse
  have pu := (stack_basic_macros out t).1 Sym.nil
  let u := Function.update t out [Sym.nil]
  have tr := stack_transfer acc (fun k => decide (k=out)) u
  have l := StackReset.stack_length r acc
  change v.reverse.length ≤ 0+n at l
  have ie : state w 0 0 [] = fun k => if k=inp then w else [] := by
    funext k; rcases k with k|k <;> cases k <;> rfl
  change (readNum true).Exec (state w 0 0 []) _ _ at a
  rw [ie] at a
  have all := StackProg.Exec.seq a (.seq b (.seq r (.seq pu tr)))
  refine ⟨_,_,all,?_,?_⟩
  · change v.reverse.reverse ++ [Sym.nil] = _
    rw [List.reverse_reverse]; rfl
  · change 3*s+3+1+(3*d+3+1+(n+1+(1+1+(3*v.reverse.length+1)))) ≤ 240*M^2
    have prod := Nat.mul_le_mul_left (16*M+32) (show ls.length≤M by omega)
    have nn := hn.trans (Nat.add_le_add_right prod 1)
    rw [Nat.add_mul,Nat.mul_assoc,← pow_two] at nn
    have mm : M ≤ M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    omega

end VHC.YoungControl.SerialCode

namespace VHC.YoungControl.UnnumberedProfile
open CookPvsNP

/-- Compute the physical profile starting at an arbitrary serial offset.
The claimed clone width is valid when the remaining interval contains all voters. -/
theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), x.2.2.length ≤ x.2.1 →
      f (Code.code x) = Code.code (cloneBallots (x.1+x.2.1) x.1 x.2.2)) ∧
    ∀ w, (¬ ∃ x : ℕ × ℕ × List (List ℕ), w = Code.code x) → f w = [] := by
  obtain ⟨a,ha,ay,aneg⟩ := SerialCode.polytime
  obtain ⟨g,hg,gy,gneg⟩ := VHC.YoungControl.clone_profile_encoding_polytime
  refine ⟨g ∘ a,polyTimeComputable_comp _ _ ha hg,?_,?_⟩
  · rintro ⟨s,d,ls⟩ h
    rw [Function.comp_apply,ay,gy]
    exact congrArg Code.code (SerialScan.expand_annotated s d ls h)
  · intro w h
    simp only [Function.comp_apply,aneg w h]
    apply gneg
    rintro ⟨ls,e⟩
    simpa [Code.code] using e

end VHC.YoungControl.UnnumberedProfile
open CookPvsNP VHC VHC.YoungControl
theorem solution : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), x.2.2.length ≤ x.2.1 →
      f (Code.code x) = Code.code (cloneBallots (x.1+x.2.1) x.1 x.2.2)) ∧
    ∀ w, (¬ ∃ x : ℕ × ℕ × List (List ℕ), w = Code.code x) → f w = [] := UnnumberedProfile.polytime
