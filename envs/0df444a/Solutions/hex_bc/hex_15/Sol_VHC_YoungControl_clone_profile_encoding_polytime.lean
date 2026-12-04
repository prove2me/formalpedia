-- Prove2me | solution 1 for VHC.YoungControl.clone_profile_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T00:28:42.252352+00:00
-- url     : https://prove2.me/submissions/689e1453-f479-4977-8507-ca73920837e7

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb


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
      rw [Nat.mul_succ] <;> omega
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
  rw [show 2+a*N=b by dsimp [b] <;> omega] at run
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


namespace VHC.YoungControl.CloneBallot
open CookPvsNP
open BlockDescriptor (Reg out digits)
open RotatedInterval (payload)

inductive Header where | stream | width | serial
  deriving DecidableEq
instance : Fintype Header where
  elems := {.stream,.width,.serial}
  complete := by intro j; cases j <;> simp
abbrev Key := Header ⊕ Reg
private abbrev stream : Key := .inl .stream
private abbrev width : Key := .inl .width
private abbrev serial : Key := .inl .serial
private abbrev scratch : Key := .inr (.inr (.inr .tmp))
private abbrev label : Key := .inr (.inl .label)
private abbrev wid : Key := .inr (.inl .width)
private abbrev ser : Key := .inr (.inl .serial)

private def header (w : List Sym) (N s : ℕ) : Header → List Sym
  | .stream => w | .width => digits N | .serial => Code.code s

def ready (w : List Sym) (N s : ℕ) (acc : List Sym) : Key → List Sym :=
  Sum.elim (header w N s) (StackReset.saved out acc)

private def stage (w : List Sym) (N s : ℕ) (l u v : List Sym) (h : ℕ) (acc : List Sym) : Key → List Sym :=
  Sum.elim (header w N s) fun j => match j with
    | .inl .label => l | .inl .width => u | .inl .serial => v
    | .inr (.inl false) => Code.code (0:ℕ) | .inr (.inl true) => Code.code h
    | .inr (.inr r) => RotatedInterval.store 0 h acc r

private def startAct (_ : Key → Option Sym) : Key → StackAct Sym
  | .inl .stream => .pop
  | .inr (.inr (.inl _)) | .inr (.inr (.inr .count)) | .inr (.inr (.inr .high)) => .push .stop
  | _ => .keep
private def bumpAct (_ : Key → Option Sym) : Key → StackAct Sym
  | .inr (.inr (.inl true)) | .inr (.inr (.inr .high)) => .push .one
  | _ => .keep

private def init : StackProg Key Sym := .seq (.act startAct) (.seq (.act bumpAct) (.act bumpAct))
noncomputable def step : StackProg Key Sym :=
  .seq init <| .seq (CutField.cut stream scratch label .stop) <| .seq (copyProg width wid scratch) <|
  .seq (copyProg serial ser scratch) (StackFrame.right (BlockDescriptor.allBlocks.seq (StackReset.reset out)))

private def clock (c N s : ℕ) :=
  (12*N+11)*c+3*N+3*s+(6*(2+c*N+N)+15)*N+15

theorem step_run (c N s : ℕ) (hs : s ≤ N) (tail acc : List Sym) :
    ∃ t ≤ 4*clock c N s+10*(c+N+s)+60,
      step.Exec (ready (.cons :: (Code.code c ++ tail)) N s acc)
        (ready tail N s (payload (cloneBlock N s c) ++ acc)) t := by
  let w := Code.code c ++ tail
  let src := ready (.cons :: w) N s acc
  have a : (StackProg.act startAct).Exec src (stage w N s [] [] [] 0 acc) 1 := by
    convert StackProg.Exec.act _ src using 1
    funext j; rcases j with j|(j|(j|j)) <;> cases j <;> rfl
  have bump (k : ℕ) : (StackProg.act bumpAct).Exec (stage w N s [] [] [] k acc)
      (stage w N s [] [] [] (k+1) acc) 1 := by
    convert StackProg.Exec.act _ _ using 1
    funext j; rcases j with j|(j|(j|j)) <;> cases j <;> rfl
  have prep := StackProg.Exec.seq a (.seq (bump 0) (bump 1))
  let z := stage w N s [] [] [] 2 acc
  let z' := stage tail N s (Code.code c) [] [] 2 acc
  have cut := CutField.cut_at stream scratch label (by decide) (by decide) (by decide) z .stop
    (digits c) (by simp [digits]) tail (by simp [z,stage,header,w,Code.code,digits,List.append_assoc]) rfl
  have e : Function.update (Function.update z stream tail) label (digits c ++ .stop :: z label) = z' := by
    funext j; rcases j with j|(j|(j|j)) <;> cases j <;> rfl
  rw [e] at cut
  let z'' := stage tail N s (Code.code c) (digits N) [] 2 acc
  have cp := stack_copy width wid scratch (by decide) (by decide) (by decide) z' rfl
  have cq := stack_copy serial ser scratch (by decide) (by decide) (by decide) z'' rfl
  have ec : Function.update z' wid (z' width ++ z' wid) = z'' := by
    funext j; rcases j with j|(j|(j|j)) <;> cases j <;> first | rfl | exact List.append_nil _
  let loaded := BlockDescriptor.state c N s 0 2 0 2 acc
  have ed : Function.update z'' ser (z'' serial ++ z'' ser) = Sum.elim (header tail N s) loaded := by
    funext j; rcases j with j|(j|(j|j)) <;> cases j <;> first | rfl | exact List.append_nil _
  rw [ec] at cp; rw [ed] at cq
  obtain ⟨n,hn,dst,run,ho⟩ := BlockDescriptor.all_exec c N s hs acc
  have small (j : Reg) (hj : j ≠ out) : (loaded j).length ≤ c+N+s+3 := by
    rcases j with j|(j|j) <;> cases j <;> simp [loaded,BlockDescriptor.state,RotatedInterval.store,
      Code.code,digits,out] at * <;> omega
  obtain ⟨k,hk,clean⟩ := StackReset.exec_then_reset out run _ small
  rw [ho] at clean
  have lifted := StackFrame.right_exec (header tail N s) clean
  have full := StackProg.Exec.seq prep (.seq cut (.seq cp (.seq cq lifted)))
  refine ⟨_,?_,full⟩
  have l : (z' width).length = N := by simp [z',stage,header,digits]
  have l' : (z'' serial).length = s+1 := by simp [z'',stage,header,Code.code]
  simp only [l,l',digits,List.length_replicate]
  change n ≤ clock c N s at hn
  omega

private def next (hd : Key → Option Sym) := decide (hd stream = some .cons)
noncomputable def ballot : StackProg Key Sym := .loop next step

private def rowClock (N s : ℕ) (cs : List ℕ) :=
  (cs.map (fun c => 4*clock c N s+10*(c+N+s)+62)).sum+1

/-- Read the logical candidates from last to first and prepend the physical
ballot in voting order. Each iteration preserves the serial and width. -/
theorem ballot_run (cs : List ℕ) (N s : ℕ) (hs : s ≤ N) (acc : List Sym) :
    ∃ t ≤ rowClock N s cs, ballot.Exec (ready (Code.code cs) N s acc)
      (ready [.nil] N s (payload (cs.reverse.flatMap (cloneBlock N s)) ++ acc)) t := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp [rowClock],.loopFalse (by rfl)⟩
  | cons c cs ih =>
    obtain ⟨a,ha,r⟩ := step_run c N s hs (Code.code cs) acc
    obtain ⟨b,hb,q⟩ := ih (payload (cloneBlock N s c) ++ acc)
    have h := StackProg.Exec.loopTrue (test := next)
      (show next (fun j => (ready (.cons :: (Code.code c ++ Code.code cs)) N s acc j).head?) = true from rfl) r q
    refine ⟨1+a+1+b,?_,?_⟩
    · simp only [rowClock,List.map_cons,List.sum_cons] at * <;> omega
    · have codeeq : Code.code (c::cs) = Sym.cons :: (Code.code c ++ Code.code cs) := by
        simp [Code.code,List.append_assoc]
      rw [codeeq]
      simpa [ballot,List.reverse_cons,payload,List.append_assoc] using h

theorem ballot_polynomial_clock (cs : List ℕ) (N s : ℕ) (hs : s ≤ N) (acc : List Sym) :
    ∃ t ≤ 200*(Code.code cs).length*(N+1)^2, ballot.Exec (ready (Code.code cs) N s acc)
      (ready [.nil] N s (payload (cs.reverse.flatMap (cloneBlock N s)) ++ acc)) t := by
  obtain ⟨t,ht,run⟩ := ballot_run cs N s hs acc
  refine ⟨t,ht.trans ?_,run⟩
  have each (c : ℕ) : 4*clock c N s+10*(c+N+s)+62 ≤ 200*(c+1)*(N+1)^2 := by
    unfold clock
    calc
      _ ≤ 4*((12*N+11)*c+3*N+3*N+(6*(2+c*N+N)+15)*N+15)+10*(c+N+N)+62 := by omega
      _ ≤ _ := by
        simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
        rw [Nat.mul_comm N c] <;> omega
  clear ht run t acc
  induction cs with
  | nil =>
    change 1 ≤ 200*1*(N+1)^2
    have pos : 0 < (N+1)^2 := by positivity
    omega
  | cons c cs ih =>
    have h := each c
    have le : (Code.code (c::cs)).length = (c+2)+(Code.code cs).length := by
      have sh : Code.code (c::cs) = Sym.cons :: (Code.code c ++ Code.code cs) := by simp [Code.code,List.append_assoc]
      rw [sh]; simp only [List.length_cons,List.length_append]
      have e : (Code.code c).length=c+1 := by simp [Code.code]
      omega
    rw [le,Nat.mul_add,Nat.add_mul]
    have m := Nat.mul_le_mul_right ((N+1)^2) (show 200*(c+1) ≤ 200*(c+2) by omega)
    simp only [rowClock,List.map_cons,List.sum_cons] at ih ⊢
    omega

end VHC.YoungControl.CloneBallot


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


namespace VHC.YoungControl.CloneBallotCode
open CookPvsNP
open CloneBallot (Key Header ready)
abbrev R := Unit ⊕ Key
abbrev raw : R := .inl ()
private abbrev buf : R := .inr (.inl .stream)
private abbrev tmp : R := .inr (.inr (.inr (.inr .tmp)))
abbrev out : R := .inr (.inr BlockDescriptor.out)

private def st (w : List Sym) (L : List ℕ) (N s : ℕ) : R → List Sym :=
  Sum.elim (fun _ => w) (ready (Code.code L) N s [.nil])

private def seedAct (_ : R → Option Sym) : R → StackAct Sym
  | .inr (.inl .stream) | .inr (.inr (.inr (.inr .output))) => .push .nil
  | .inr (.inl .serial) => .push .stop
  | _ => .keep

private theorem seed_run (w : List Sym) :
    (StackProg.act seedAct).Exec (fun j => if j=raw then w else []) (st w [] 0 0) 1 := by
  convert StackProg.Exec.act _ _ using 1
  funext j; rcases j with j|(j|(j|(j|j))) <;> cases j <;> rfl

private def readAct (serial : Bool) (_ : R → Option Sym) : R → StackAct Sym
  | .inl _ => .pop
  | .inr (.inl .width) => .push .one
  | .inr (.inl .serial) => if serial then .push .one else .keep
  | _ => .keep
private def digit (h : R → Option Sym) := decide (h raw = some .one)
private def readField (b : Bool) : StackProg R Sym :=
  .seq (.loop digit (.act (readAct b))) (popProg raw)

private theorem read_run (b : Bool) (n N s : ℕ) (tail : List Sym) :
    (readField b).Exec (st (Code.code n ++ tail) [] N s)
      (st tail [] (N+n) (if b then s+n else s)) (3*n+3) := by
  have lp (m k : ℕ) :
      (StackProg.loop digit (.act (readAct b))).Exec
        (st (Code.code m ++ tail) [] (N+k) (if b then s+k else s))
        (st (.stop :: tail) [] (N+(k+m)) (if b then s+(k+m) else s)) (3*m+1) := by
    induction m generalizing k with
    | zero => exact .loopFalse (by rfl)
    | succ m ih =>
      let src := st (Code.code (m+1) ++ tail) [] (N+k) (if b then s+k else s)
      have act : (StackProg.act (readAct b)).Exec src
          (st (Code.code m ++ tail) [] (N+(k+1)) (if b then s+(k+1) else s)) 1 := by
        convert StackProg.Exec.act _ src using 1
        funext j; rcases j with j|(j|(j|(j|j))) <;> cases j <;> cases b <;> rfl
      have yes : digit (fun j => (src j).head?) = true := by simp [digit,src,st,Code.code,List.replicate_succ]
      have e := StackProg.Exec.loopTrue (test := digit) yes act (ih (k+1))
      simpa [src,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e
  have l := lp n 0
  simp only [Nat.zero_add,Nat.add_zero,ite_self] at l
  let v := if b then s+n else s
  have pop : (popProg raw).Exec (st (.stop :: tail) [] (N+n) v) (st tail [] (N+n) v) 1 := by
    convert (stack_basic_macros raw (st (.stop :: tail) [] (N+n) v)).2.1 using 1
    funext j; rcases j with j|j <;> rfl
  exact .seq l pop

private def more (h : R → Option Sym) := decide (h raw = some .cons)
private def reverseFields : StackProg R Sym := .loop more (CutField.cut raw tmp buf .stop)

private theorem reverse_run (xs ys : List ℕ) (N s : ℕ) :
    ∃ t ≤ 12*(Code.code xs).length, reverseFields.Exec (st (Code.code xs) ys N s)
      (st [.nil] (xs.reverse ++ ys) N s) t := by
  induction xs generalizing ys with
  | nil => exact ⟨1,by decide,.loopFalse (by rfl)⟩
  | cons x xs ih =>
    let src := st (Code.code (x::xs)) ys N s
    let pre := Sym.cons :: BlockDescriptor.digits x
    have shape (v : ℕ) (l : List ℕ) : Code.code (v::l) = Sym.cons :: (Code.code v ++ Code.code l) := by
      simp [Code.code,List.append_assoc]
    have shape' : src raw = pre ++ .stop :: Code.code xs := by
      change Code.code (x::xs) = _
      rw [shape]; simp [pre,BlockDescriptor.digits,Code.code,List.append_assoc]
    have cut := CutField.cut_at raw tmp buf (by decide) (by decide) (by decide) src .stop pre
      (by simp [pre,BlockDescriptor.digits]) (Code.code xs) shape' rfl
    have eq : Function.update (Function.update src raw (Code.code xs)) buf (pre ++ .stop :: src buf) =
        st (Code.code xs) (x::ys) N s := by
      funext j; rcases j with j|(j|j)
      · rfl
      · cases j <;> first | rfl | (change pre ++ .stop :: Code.code ys = Code.code (x::ys); rw [shape]; simp [pre,BlockDescriptor.digits,Code.code,List.append_assoc])
      · rfl
    rw [eq] at cut
    obtain ⟨t,ht,r⟩ := ih (x::ys)
    have h := StackProg.Exec.loopTrue (test := more) (show more (fun j => (src j).head?) = true from rfl) cut r
    refine ⟨1+(6*pre.length+8)+1+t,?_,?_⟩
    · rw [shape]; simp [pre,BlockDescriptor.digits,Code.code] at * <;> omega
    · simpa [reverseFields,src,List.reverse_cons,List.append_assoc] using h

private noncomputable def machine : StackProg R Sym :=
  .seq (.act seedAct) <| .seq (readField true) <| .seq (readField false) <|
  .seq reverseFields (StackFrame.right CloneBallot.ballot)

/-- The row machine can be invoked as a subroutine before composing with a
profile scan. Its clock is measured on the encoded descriptor. -/
theorem row_run (x : ℕ × ℕ × List ℕ) :
    ∃ t n, machine.Exec (fun j => if j=raw then Code.code x else []) t n ∧
      t out = Code.code (x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)) ∧
      n ≤ 250*((Code.code x).length+1)^3 := by
  rcases x with ⟨s,d,cs⟩
  let N := s+d
  let w := Code.code (s,d,cs)
  have seed := seed_run w
  have a := read_run true s 0 0 (Code.code d ++ Code.code cs)
  have b := read_run false d s s (Code.code cs)
  simp only [if_true,Nat.zero_add] at a b
  obtain ⟨t,ht,rev⟩ := reverse_run cs [] N s
  simp only [List.append_nil] at rev
  obtain ⟨u,hu,ball⟩ := CloneBallot.ballot_polynomial_clock cs.reverse N s (by dsimp [N] <;> omega) [.nil]
  have lift := StackFrame.right_exec (fun _ : Unit => [Sym.nil]) ball
  have run := StackProg.Exec.seq seed (.seq a (.seq b (.seq rev lift)))
  refine ⟨_,_,run,?_,?_⟩
  · change RotatedInterval.payload (cs.reverse.reverse.flatMap _) ++ [.nil] = _
    rw [List.reverse_reverse]; rfl
  · have size (xs : List ℕ) : (Code.code xs).length = xs.sum+2*xs.length+1 := by
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        have sh : Code.code (c::xs) = Sym.cons :: (Code.code c ++ Code.code xs) := by simp [Code.code,List.append_assoc]
        rw [sh]; simp only [List.length_cons,List.length_append,List.sum_cons,ih]
        have e : (Code.code c).length=c+1 := by simp [Code.code]
        omega
    have rl : (Code.code cs.reverse).length=(Code.code cs).length := by simp [size]
    rw [rl] at hu
    let L := w.length+1
    have len : L=s+d+(Code.code cs).length+3 := by
      change (Code.code s ++ (Code.code d ++ Code.code cs)).length+1=_
      simp only [List.length_append]
      have h (n : ℕ) : (Code.code n).length=n+1 := by simp [Code.code]
      rw [h,h] <;> omega
    have p := Nat.mul_le_mul (show 200*(Code.code cs).length ≤ 200*L by omega)
      (Nat.pow_le_pow_left (show N+1≤L by dsimp [N] <;> omega) 2)
    have l1 : L≤L*L := by simpa using Nat.mul_le_mul_left L (show 1≤L by omega)
    have l2 : L*L≤L*(L*L) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (L*L) (show 1≤L by omega)
    change 1+1+(3*s+3+1+(3*d+3+1+(t+1+u)))≤250*L^3
    have hu' := hu.trans p
    simp only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_assoc] at hu' ⊢
    omega

/-- A reusable invocation consumes a descriptor, produces its entire encoded
physical ballot, and clears every other register. -/
noncomputable def rowMachine := machine.seq (StackReset.reset out)

theorem reusable_row (x : ℕ × ℕ × List ℕ) :
    ∃ n ≤ 1005*((Code.code x).length+1)^3, rowMachine.Exec
      (fun j => if j=raw then Code.code x else [])
      (StackReset.saved out (Code.code (x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)))) n := by
  obtain ⟨t,n,hr,ho,hn⟩ := row_run x
  obtain ⟨k,hk,h⟩ := StackReset.exec_then_reset out hr (Code.code x).length
    (by intro j hj; split <;> simp)
  rw [ho] at h
  have h₁ : (Code.code x).length+1 ≤ ((Code.code x).length+1)^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < (Code.code x).length+1) (by decide : 1 ≤ 3)
  exact ⟨k,by omega,h⟩

theorem polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × ℕ × List ℕ, f (Code.code x) =
        Code.code (x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1))) ∧
      ∀ w, (¬ ∃ x : ℕ × ℕ × List ℕ, w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes raw out (by decide) machine _ 250 3
  exact row_run

end VHC.YoungControl.CloneBallotCode


namespace VHC.YoungControl.ProfileRows
open CookPvsNP
abbrev Descriptor := ℕ × ℕ × List ℕ
def expand (x : Descriptor) := x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)
def rowPrefix (x : Descriptor) := Code.code x.1 ++ Code.code x.2.1 ++ RotatedInterval.payload x.2.2

theorem row_word (x : Descriptor) : Code.code x = rowPrefix x ++ [.nil] := by
  rcases x with ⟨s,d,l⟩
  simp [Code.code,rowPrefix,RotatedInterval.payload,List.append_assoc]

theorem nil_not_mem (x : Descriptor) : Sym.nil ∉ rowPrefix x := by
  simp [rowPrefix,Code.code,RotatedInterval.payload]

inductive Outer where | input | tmp | acc
  deriving DecidableEq
instance : Fintype Outer where
  elems := {.input,.tmp,.acc}
  complete := by intro j; cases j <;> simp
open Outer
abbrev K := Outer ⊕ CloneBallotCode.R
private def bank (w a : List Sym) : Outer → List Sym
  | .input => w | .tmp => [] | .acc => a
def state (w a : List Sym) : K → List Sym := Sum.elim (bank w a) (fun _ => [])
private abbrev i : K := .inl input
private abbrev j : K := .inl tmp
private abbrev a : K := .inl acc
private abbrev p : K := .inr CloneBallotCode.raw
private abbrev q : K := .inr CloneBallotCode.out
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i j p .nil) <|
  .seq (StackFrame.right CloneBallotCode.rowMachine) <|
  .seq (pushProg a .cons) (transferProg q (fun k => decide (k=a)))

theorem step_exec (x : Descriptor) (tail acc : List Sym) :
    ∃ n ≤ 4100*((Code.code x).length+1)^3, step.Exec
      (state (.cons :: (Code.code x ++ tail)) acc)
      (state tail ((Code.code (expand x)).reverse ++ .cons :: acc)) n := by
  let w := Code.code x
  have pop := (stack_basic_macros i (state (.cons :: (w ++ tail)) acc)).2.1
  have popEq : Function.update (state (.cons :: (w ++ tail)) acc) i (w ++ tail) = state (w ++ tail) acc := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  change (popProg i).Exec _ (Function.update _ i (w ++ tail)) 1 at pop
  rw [popEq] at pop
  have cut := CutField.cut_at i j p (by decide) (by decide) (by decide)
    (state (w ++ tail) acc) .nil (rowPrefix x) (nil_not_mem x) tail
    (by simp [state,i,bank,w,row_word,List.append_assoc]) rfl
  let inner := fun k => if k=CloneBallotCode.raw then w else []
  have cutEq : Function.update (Function.update (state (w ++ tail) acc) i tail) p
      (rowPrefix x ++ .nil :: state (w ++ tail) acc p) = Sum.elim (bank tail acc) inner := by
    funext k; rcases k with k|k
    · cases k <;> rfl
    · by_cases h : k=CloneBallotCode.raw <;> simp [state,bank,inner,p,i,Function.update,h,w,row_word]
  rw [cutEq] at cut
  obtain ⟨n,hn,row⟩ := CloneBallotCode.reusable_row x
  let y := Code.code (expand x)
  let ss := Sum.elim (bank tail acc) (StackReset.saved CloneBallotCode.out y)
  have lift := StackFrame.right_exec (bank tail acc) row
  change (StackFrame.right _).Exec (Sum.elim (bank tail acc) inner) ss n at lift
  have push := (stack_basic_macros a ss).1 Sym.cons
  let u := Function.update ss a (Sym.cons :: acc)
  have tr := stack_transfer q (fun k => decide (k=a)) u
  have endEq : transferStore q (fun k => decide (k=a)) u = state tail (y.reverse ++ .cons :: acc) := by
    funext k; rcases k with k|k
    · cases k <;> rfl
    · by_cases h : k=CloneBallotCode.out
      · subst k; rfl
      · have hh : (Sum.inr k : K) ≠ q := fun e => h (Sum.inr.inj e)
        unfold transferStore
        rw [if_neg hh]
        change StackReset.saved CloneBallotCode.out y k = []
        exact if_neg h
  rw [endEq] at tr
  have run := StackProg.Exec.seq pop (.seq cut (.seq lift (.seq push tr)))
  refine ⟨_,?_,run⟩
  have yl := StackReset.stack_length row CloneBallotCode.out
  change (StackReset.saved CloneBallotCode.out y CloneBallotCode.out).length ≤ _ at yl
  simp [StackReset.saved,CloneBallotCode.out,CloneBallotCode.raw] at yl
  have L : (rowPrefix x).length+1 = w.length := by simp [w,row_word]
  have hL : w.length+1 ≤ (w.length+1)^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0<w.length+1) (by decide : 1 ≤ 3)
  change 1+1+(6*(rowPrefix x).length+8+1+(n+1+(1+1+(3*y.length+1)))) ≤ 4100*(w.length+1)^3
  change n ≤ 1005*(w.length+1)^3 at hn
  omega

private def more (h : K → Option Sym) := decide (h i = some .cons)
noncomputable def scan : StackProg K Sym := .loop more step
private def payload (xs : List Descriptor) :=
  xs.flatMap (fun x => Sym.cons :: Code.code (expand x))

theorem scan_exec (xs : List Descriptor) (acc : List Sym) (M : ℕ)
    (bounded : ∀ x ∈ xs, (Code.code x).length+1 ≤ M) :
    ∃ n ≤ (4100*M^3+2)*xs.length+1, scan.Exec (state (Code.code xs) acc)
      (state [.nil] ((payload xs).reverse ++ acc)) n := by
  induction xs generalizing acc with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons x xs ih =>
    have shape : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
      simp [Code.code,List.append_assoc]
    obtain ⟨j,hj,row⟩ := step_exec x (Code.code xs) acc
    obtain ⟨k,hk,rest⟩ := ih ((Code.code (expand x)).reverse ++ .cons :: acc)
      (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun r => ((state (.cons :: (Code.code x ++ Code.code xs)) acc) r).head?) = true by rfl) row rest
    have le := Nat.mul_le_mul_left 4100 (Nat.pow_le_pow_left (bounded x (by simp)) 3)
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simpa [scan,shape,payload,List.reverse_append,List.append_assoc] using e

/-- Map the clone operation over an arbitrary list of serial, residual-width,
and ranking descriptors in a single streaming pass. -/
theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ xs : List Descriptor, f (Code.code xs) = Code.code (xs.map expand)) ∧
    ∀ w, (¬ ∃ xs : List Descriptor, w = Code.code xs) → f w = [] := by
  let finish : StackProg K Sym := transferProg a (fun k => decide (k=p))
  apply StackGuard.compile_codes i p (by decide) (.seq scan (.seq (pushProg p .nil) finish)) _ 17000 4
  intro xs
  let w := Code.code xs
  let M := w.length+1
  have size (ys : List Descriptor) : ys.length ≤ (Code.code ys).length ∧
      ∀ x ∈ ys, (Code.code x).length+1 ≤ (Code.code ys).length := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      have eq : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  obtain ⟨n,hn,run⟩ := scan_exec xs [] M (fun x h => Nat.le_succ_of_le ((size xs).2 x h))
  simp only [List.append_nil] at run
  let src := state [.nil] (payload xs).reverse
  have push := (stack_basic_macros p src).1 Sym.nil
  let u := Function.update src p [Sym.nil]
  have tr := stack_transfer a (fun k => decide (k=p)) u
  have init : state w [] = fun k => if k=i then w else [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  change scan.Exec (state w []) src n at run
  have length := StackReset.stack_length run a
  change (payload xs).reverse.length ≤ 0+n at length
  rw [init] at run
  have total := StackProg.Exec.seq run (.seq push tr)
  refine ⟨_,_,total,?_,?_⟩
  · change (payload xs).reverse.reverse ++ [.nil] = _
    simp [payload,Code.code,List.flatMap_map,Function.comp_def]
  · have hxs := (size xs).1
    have hM : xs.length ≤ M := Nat.le_succ_of_le hxs
    have prod := Nat.mul_le_mul_left (4100*M^3+2) hM
    have mono : M ≤ M^4 := by
      simpa using Nat.pow_le_pow_right (by dsimp [M] <;> omega : 0<M) (by decide : 1≤4)
    have pos : 0<M := Nat.zero_lt_succ _
    change n+1+(1+1+(3*(payload xs).reverse.length+1)) ≤ 17000*M^4
    have hn' := hn.trans (Nat.add_le_add_right prod 1)
    rw [show (4100*M^3+2)*M = 4100*M^4+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at hn'
    omega

end VHC.YoungControl.ProfileRows

open CookPvsNP VHC VHC.YoungControl
theorem solution : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ xs : List (ℕ × ℕ × List ℕ), f (Code.code xs) =
        Code.code (xs.map (fun x => x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)))) ∧
      ∀ w, (¬ ∃ xs : List (ℕ × ℕ × List ℕ), w = Code.code xs) → f w = [] := ProfileRows.polytime
