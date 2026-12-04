-- Prove2me | solution 1 for VHC.YoungControl.add_election_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T00:18:44.531879+00:00
-- url     : https://prove2.me/submissions/b67a5d96-9703-4e0f-aae3-9a3c8705c022

import Theorems.hex_8a.hex_b9.Thm_VHC_YoungControl_raw_voter_profiles_encoding_polytime
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd


namespace VHC.EncodedPair
open CookPvsNP

private abbrev A := Option (Sym ⊕ Sym)
private def erase : A → Option Sym
  | none => none | some (.inl a) | some (.inr a) => some a
private def tag (a : Sym) : A := some (.inr a)
private def clean (w : List A) := none :: (w.filterMap erase).map tag

inductive Cell where | input | rev | out
  deriving DecidableEq
instance : Fintype Cell where
  elems := {.input,.rev,.out}
  complete := by intro j; cases j <;> simp
open Cell
private def st (w r : List A) : Cell → List A
  | .input => w | .rev => r | .out => []
private def act (h : Cell → Option A) : Cell → StackAct A
  | .input => .pop
  | .rev => match (h input).bind erase with | none => .keep | some x => .push (tag x)
  | .out => .keep
private def more (h : Cell → Option A) := (h input).isSome

private theorem loop_run (w r : List A) :
    (StackProg.loop more (.act act)).Exec (st w r) (st [] (((w.filterMap erase).map tag).reverse ++ r)) (3*w.length+1) := by
  induction w generalizing r with
  | nil => exact .loopFalse (by rfl)
  | cons a w ih =>
    let r' := match erase a with | none => r | some x => tag x::r
    have one : (StackProg.act act).Exec (st (a::w) r) (st w r') 1 := by
      convert StackProg.Exec.act _ _ using 1
      funext j; cases j <;> rcases a with _ | (x|x) <;> rfl
    have h := StackProg.Exec.loopTrue (test := more) (by rfl) one (ih r')
    rcases a with _ | (x|x) <;>
      simpa [r',List.filterMap_cons,erase,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private def machine : StackProg Cell A := .seq (.loop more (.act act))
  (.seq (transferProg rev (fun j => decide (j=out))) (pushProg out none))

private theorem clean_polytime : PolyTimeComputable clean := by
  obtain ⟨k,hk⟩ := polynomial_absorb 8 1 8
  apply stack_program_polytime machine input out clean k
  intro w
  let v := (w.filterMap erase).map tag
  let mid := st [] v.reverse
  have l := loop_run w []
  simp only [List.append_nil] at l
  have cp := stack_transfer rev (fun j => decide (j=out)) mid
  let z := transferStore rev (fun j => decide (j=out)) mid
  have push := (stack_basic_macros out z).1 (none : A)
  have run := StackProg.Exec.seq l (.seq cp push)
  have eq : st w [] = fun j => if j=input then w else [] := by funext j; cases j <;> rfl
  rw [eq] at run
  refine ⟨_,_,?_,run,?_⟩
  · have len : (mid rev).length ≤ w.length := by
      simpa [mid,st,v] using (List.length_filterMap_le (f := erase) (l := w))
    exact le_trans (by have := hk w.length; simp only [pow_one] <;> omega) (hk w.length)
  · simp [clean,z,mid,st,transferStore,v]

/-- Parallel evaluation with untagged concatenation of the resulting words. -/
theorem append {B : Type} [Fintype B] (f g : List B → List Sym) (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  let both := fun w => (f w).map (some ∘ Sum.inl) ++ none :: (g w).map (some ∘ Sum.inr)
  have hb : PolyTimeComputable both := polyTimeComputable_tagged_pair _ _ hf hg
  obtain ⟨snd,hs,decode⟩ := polyTimeComputable_pairSnd Sym Sym
  have h := polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _ hb clean_polytime) hs
  have eraseL (l : List Sym) : (l.map (some ∘ Sum.inl)).filterMap erase = l := by
    induction l with | nil => rfl | cons a l ih => simpa [erase] using congrArg (List.cons a) ih
  have eraseR (l : List Sym) : (l.map (some ∘ Sum.inr)).filterMap erase = l := by
    induction l with | nil => rfl | cons a l ih => simpa [erase] using congrArg (List.cons a) ih
  have eq : snd ∘ (clean ∘ both) = (fun w => f w ++ g w) := by
    funext w
    have he : clean (both w) = ([] : List Sym).map (some ∘ Sum.inl) ++ none :: (f w ++ g w).map (some ∘ Sum.inr) := by
      simp only [both,clean,List.filterMap_append,List.filterMap_cons,erase,eraseL,eraseR,List.map_nil,List.nil_append]
      rfl
    change snd (clean (both w)) = _
    rw [he]; exact decode [] (f w ++ g w)
  rw [← eq]; exact h

/-- A typed encoding realized by a total Cook transducer, returning the empty
word when its input is outside the domain code. -/
def Computes {α : Type} [Code α] (value : α → List Sym) :=
  ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ (∀ x, f (Code.code x) = value x) ∧
    ∀ w, (¬ ∃ x : α, w = Code.code x) → f w = []

theorem parallel {α : Type} [Code α] {F G : α → List Sym} (hF : Computes F) (hG : Computes G) :
    Computes (fun x => F x ++ G x) := by
  obtain ⟨f,hf,yes,no⟩ := hF
  obtain ⟨g,hg,yes',no'⟩ := hG
  exact ⟨_,append _ _ hf hg,fun x => by simp [yes,yes'],fun w h => by simp [no w h,no' w h]⟩

theorem chain {α β : Type} [Code α] [Code β] {F : α → β} {G : β → List Sym}
    (hF : Computes (fun x => Code.code (F x))) (hG : Computes G)
    (nonempty : ∀ x : β, Code.code x ≠ []) : Computes (fun x => G (F x)) := by
  obtain ⟨f,hf,yes,no⟩ := hF
  obtain ⟨g,hg,yes',no'⟩ := hG
  refine ⟨g ∘ f,polyTimeComputable_comp _ _ hf hg,fun x => by simp [yes,yes'],?_⟩
  intro w hw
  simp only [Function.comp_apply,no w hw]
  exact no' [] (fun ⟨x,h⟩ => nonempty x h.symm)

end VHC.EncodedPair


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


namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

structure Field (K : Type) where
  target : K
  term : Sym
  data : List Sym

def Field.word (f : Field K) := f.data ++ [f.term]

def separate (i j : K) : List (K × Sym) → StackProg K Sym
  | [] => .act (fun _ _ => .keep)
  | (o,d)::fs => .seq (cut i j o d) (separate i j fs)

def syntaxOf (fs : List (Field K)) := fs.map fun f => (f.target,f.term)
def words (fs : List (Field K)) := fs.flatMap Field.word
def steps (fs : List (Field K)) := (fs.map fun f => 6*f.data.length+9).sum+1

def place (i : K) (tailWord : List Sym) (st : K → List Sym) :
    List (Field K) → (K → List Sym)
  | [] => st
  | f :: fs => place i tailWord
      (Function.update (Function.update st i (words fs ++ tailWord)) f.target (f.word ++ st f.target)) fs

theorem separate_exec (i j : K) (hne : i ≠ j) (fs : List (Field K))
    (legal : ∀ f ∈ fs, i ≠ f.target ∧ j ≠ f.target ∧ f.term ∉ f.data)
    (s : List Sym) (st : K → List Sym) (hi : st i = words fs ++ s) (hj : st j = []) :
    (separate i j (syntaxOf fs)).Exec st (place i s st fs) (steps fs) := by
  induction fs generalizing st with
  | nil =>
    exact StackProg.Exec.act (fun _ _ => StackAct.keep) st
  | cons f fs ih =>
    obtain ⟨hio,hjo,hd⟩ := legal f (by simp)
    have hin : st i = f.data ++ f.term :: (words fs ++ s) := by
      simpa [words,Field.word,List.append_assoc] using hi
    have run := cut_at i j f.target hne hio hjo st f.term f.data hd _ hin hj
    let next := Function.update (Function.update st i (words fs ++ s)) f.target (f.word ++ st f.target)
    have htail := ih (fun f hf => legal f (List.mem_cons_of_mem _ hf)) next
      (by simp [next,hio]) (by simp [next,hjo,Ne.symm hne,hj])
    have eqword : f.data ++ f.term :: st f.target = f.word ++ st f.target := by simp [Field.word,List.append_assoc]
    rw [eqword] at run
    have total := StackProg.Exec.seq run htail
    change StackProg.Exec _ _ (place i s next fs) _
    have hc : steps (f::fs) = 6*f.data.length+8+1+steps fs := by simp [steps] <;> omega
    rw [hc]
    exact total

/-- Each of the five graph fields uses its own terminating character. -/
private def vertices (v : List ℕ) : List Sym := v.flatMap fun n => .cons :: Code.code n
private def edges (es : List (ℕ × ℕ)) : List Sym := es.flatMap fun e => .cons :: Code.code e
private def unary (n : ℕ) := List.replicate n Sym.one

def graphFields (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) : List (Field K) :=
  [⟨slots 0,.nil,vertices v⟩,⟨slots 1,.nil,vertices u⟩,⟨slots 2,.nil,edges es⟩,
   ⟨slots 3,.stop,unary k⟩,⟨slots 4,.stop,unary p⟩]

theorem graphFields_word (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) :
    words (graphFields slots v u es k p) = Code.code (v,u,es,k,p) := by
  change _ = (vertices v ++ [.nil]) ++ ((vertices u ++ [.nil]) ++
    ((edges es ++ [.nil]) ++ ((unary k ++ [.stop]) ++ (unary p ++ [.stop]))))
  simp [words,graphFields,Field.word,List.append_assoc]

theorem graphFields_valid (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) :
    ∀ f ∈ graphFields slots v u es k p, f.term ∉ f.data := by
  have nn (n : ℕ) : Sym.nil ∉ Code.code n := by
    change Sym.nil ∉ List.replicate n Sym.one ++ [Sym.stop]
    simp
  have ne (e : ℕ × ℕ) : Sym.nil ∉ Code.code e := by
    change Sym.nil ∉ Code.code e.1 ++ Code.code e.2
    simp [nn]
  intro f hf
  simp only [graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [vertices,edges,unary,nn,ne]

end VHC.CutField


namespace VHC.CutField
open CookPvsNP

inductive Wire where
  | input | scratch | registered | pool | edges | budget | preferred
  deriving DecidableEq

instance : Fintype Wire where
  elems := {.input,.scratch,.registered,.pool,.edges,.budget,.preferred}
  complete := by intro j; cases j <;> simp

private def slot : Fin 5 → Wire := fun i => match i.val with
  | 0 => .registered | 1 => .pool | 2 => .edges | 3 => .budget | _ => .preferred

def splitGraph : StackProg Wire Sym := separate .input .scratch
  [(.registered,.nil),(.pool,.nil),(.edges,.nil),(.budget,.stop),(.preferred,.stop)]

def splitStore (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ)
    (tailWord : List Sym) : Wire → List Sym
  | .input => tailWord
  | .scratch => []
  | .registered => Code.code v
  | .pool => Code.code u
  | .edges => Code.code es
  | .budget => Code.code k
  | .preferred => Code.code p

theorem splitGraph_exec (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (tailWord : List Sym) :
    let w := Code.code (v,u,es,k,p)
    splitGraph.Exec (fun j => if j = .input then w ++ tailWord else [])
      (splitStore v u es k p tailWord) (6*w.length+16) := by
  let fs := graphFields slot v u es k p
  let w := Code.code (v,u,es,k,p)
  let st := fun j : Wire => if j = .input then w ++ tailWord else []
  have good : ∀ f ∈ fs, Wire.input ≠ f.target ∧ Wire.scratch ≠ f.target ∧ f.term ∉ f.data := by
    intro f hf
    have hd := graphFields_valid slot v u es k p f hf
    refine ⟨?_,?_,hd⟩ <;> simp only [fs,graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf <;>
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> (intro e; cases e)
  have run := separate_exec Wire.input Wire.scratch (by decide) fs good tailWord st
    (by simp [st,w,fs,graphFields_word]) (by rfl)
  have store_eq : place .input tailWord st fs = splitStore v u es k p tailWord := by
    funext j
    cases j <;> first | rfl | (change _ ++ [] = _; rw [List.append_nil]; rfl)
  have count (l : List (Field Wire)) : steps l + 2 = 6*(words l).length+3*l.length+3 := by
    induction l with
    | nil => rfl
    | cons f l ih =>
      simp only [steps,List.map_cons,List.sum_cons] at ih ⊢
      simp only [words,List.flatMap_cons,List.length_append,Field.word,List.length_cons,
        List.length_nil,Nat.mul_add] at *
      omega
  have hc := count fs
  rw [show words fs = w from graphFields_word ..] at hc
  have hlen : fs.length = 5 := rfl
  rw [hlen] at hc
  rw [store_eq,show steps fs = 6*w.length+16 by omega] at run
  exact run

end VHC.CutField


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


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

-- The two operand stacks begin with unary fields. All remaining data are arbitrary.
def fields (i j : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = j then t else base k

def digits (n : ℕ) (s : List Sym) := List.replicate n Sym.one ++ .stop :: s

def syncTest (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .one ∧ h j = some .one)

def sync (i j : K) : StackProg K Sym :=
  .loop (syncTest i j) (.act (fun _ k => if k = i ∨ k = j then .pop else .keep))

private theorem digits_succ (n : ℕ) (s : List Sym) : digits (n+1) s = .one :: digits n s := by
  simp [digits,List.replicate_succ]

private theorem pop_both (i j : K) (hd : i ≠ j) (base : K → List Sym) (s t : List Sym) :
    StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i ∨ k = j then .pop else .keep)
      (fields i j base (.one::s) (.one::t)) = fields i j base s t := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;>
    simp_all [fields,StackProg.applyAct,StackAct.apply]

theorem sync_exec (i j : K) (hd : i ≠ j) (base : K → List Sym)
    (n m : ℕ) (s t : List Sym) :
    StackProg.Exec (sync i j) (fields i j base (digits n s) (digits m t))
      (fields i j base (digits (n-m) s) (digits (m-n) t)) (3*min n m+1) := by
  induction n generalizing m with
  | zero =>
    simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
      (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
      (s := fields i j base (digits 0 s) (digits m t)) (by simp [syncTest,fields,digits]))
  | succ n ih =>
    cases m with
    | zero =>
      simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
        (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
        (s := fields i j base (digits (n+1) s) (digits 0 t)) (by simp [syncTest,fields,digits,Ne.symm hd]))
    | succ m =>
      have step := StackProg.Exec.act
        (fun (_ : K → Option Sym) k => if k = i ∨ k = j then StackAct.pop else .keep)
        (fields i j base (.one::digits n s) (.one::digits m t))
      rw [pop_both _ _ hd] at step
      have run := StackProg.Exec.loopTrue (test := syncTest i j)
        (by simp [syncTest,fields,Ne.symm hd]) step (ih m)
      simpa [sync,digits_succ,Nat.succ_sub_succ_eq_sub,Nat.succ_min_succ,
        Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

def atStops (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .stop ∧ h j = some .stop)

theorem test_after_sync (i j : K) (hd : i ≠ j) (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    atStops i j (fun k => (fields i j base (digits (n-m) s) (digits (m-n) t) k).head?) =
      decide (n = m) := by
  have stop (u : ℕ) (r : List Sym) : (digits u r).head? = some .stop ↔ u = 0 := by
    cases u <;> simp [digits,List.replicate_succ]
  simp [atStops,fields,Ne.symm hd,stop,Nat.sub_eq_zero_iff_le]
  rcases lt_trichotomy n m with h | rfl | h
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_lt h]
  · simp
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_gt h]

private def eat (i : K) : StackProg K Sym :=
  .act (fun _ k => if k = i then .pop else .keep)

private def skipDigits (i : K) : StackProg K Sym :=
  .loop (fun h => decide (h i = some .one)) (eat i)

def skip (i : K) : StackProg K Sym := .seq (skipDigits i) (eat i)

/-- The current fields are on separate stacks. This abstraction also allows
unrelated scratch stacks to hold arbitrary values. -/
private theorem eat_exec (i : K) (base : K → List Sym) (a : Sym) (t : List Sym) :
    (eat i).Exec (Function.update base i (a::t)) (Function.update base i t) 1 := by
  unfold eat
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (Function.update base i (a::t))
  convert h using 1
  funext k
  by_cases hk : k = i <;> simp [StackProg.applyAct,StackAct.apply,hk,Function.update]

private theorem skipDigits_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skipDigits i).Exec (Function.update base i (digits n t))
      (Function.update base i (.stop :: t)) (3*n+1) := by
  induction n with
  | zero => apply StackProg.Exec.loopFalse; simp [digits]
  | succ n ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp) (eat_exec i base .one (digits n t)) ih
    simpa [digits_succ,skipDigits,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem skip_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skip i).Exec (Function.update base i (digits n t)) (Function.update base i t) (3*n+3) :=
  StackProg.Exec.seq (skipDigits_exec i base n t) (eat_exec i base .stop t)

private def flag (k : K) (a : Sym) : StackProg K Sym :=
  .act (fun _ j => if j = k then .push a else .keep)

private theorem flag_exec (k : K) (a : Sym) (base : K → List Sym) :
    (flag k a).Exec base (Function.update base k (a::base k)) 1 := by
  unfold flag
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) j => if j = k then StackAct.push a else .keep) base
  convert h using 1
  funext j
  by_cases hj : j = k <;> simp [StackProg.applyAct,StackAct.apply,hj,Function.update]

def compareProg (i j out : K) : StackProg K Sym :=
  .seq (sync i j)
    (.seq (.branch (atStops i j) (flag out .one) (flag out .stop))
      (.seq (skip i) (skip j)))

/-- Compare two encoded numbers and consume both fields. The result is pushed
onto a third stack as a single symbol. The two input suffixes survive. -/
theorem compare_exec (i j out : K) (hij : i ≠ j) (hio : i ≠ out) (hjo : j ≠ out)
    (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    ∃ steps ≤ 3*(n+m)+12, (compareProg i j out).Exec
      (fields i j base (digits n s) (digits m t))
      (fields i j (Function.update base out ((if n = m then Sym.one else .stop)::base out)) s t) steps := by
  let initial := fields i j base (digits (n-m) s) (digits (m-n) t)
  let result := if n = m then Sym.one else .stop
  let changed := Function.update base out (result :: base out)
  let tests := StackProg.branch (atStops i j) (flag out .one) (flag out .stop)
  have htest := test_after_sync i j hij base n m s t
  have branchRun : tests.Exec initial (Function.update initial out (result::initial out)) 2 := by
    dsimp only [tests]
    by_cases h : n = m
    · rw [show result = Sym.one from if_pos h]
      exact StackProg.Exec.branchTrue (n := 1) (test := atStops i j) (q := flag out .stop) (s := initial) (htest.trans (decide_eq_true h)) (flag_exec out .one initial)
    · rw [show result = Sym.stop from if_neg h]
      exact StackProg.Exec.branchFalse (n := 1) (test := atStops i j) (p := flag out .one) (s := initial) (htest.trans (decide_eq_false h)) (flag_exec out .stop initial)
  have post : Function.update initial out (result::initial out) =
      fields i j changed (digits (n-m) s) (digits (m-n) t) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = out <;>
      simp_all [initial,fields,changed,Function.update]
  rw [post] at branchRun
  have clean₁ := skip_exec i (fields i j changed s (digits (m-n) t)) (n-m) s
  have clean₂ := skip_exec j (fields i j changed s t) (m-n) t
  have upd₁ (u v w : List Sym) : Function.update (fields i j changed v w) i u = fields i j changed u w := by
    funext k; by_cases h : k = i <;> simp [Function.update,fields,h]
  have upd₂ (u v w : List Sym) : Function.update (fields i j changed u v) j w = fields i j changed u w := by
    funext k; by_cases h : k = j <;> simp [Function.update,fields,h,Ne.symm hij]
  simp only [upd₁] at clean₁
  simp only [upd₂] at clean₂
  refine ⟨_,?_,StackProg.Exec.seq (sync_exec i j hij base n m s t)
    (StackProg.Exec.seq branchRun (StackProg.Exec.seq clean₁ clean₂))⟩
  omega

end VHC.UnaryCompare


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
inductive Reg where | input | key | work | scratch | output
  deriving DecidableEq
instance : Fintype Reg where
  elems := {.input,.key,.work,.scratch,.output}
  complete := by intro x; cases x <;> simp
abbrev Key (X : Type) := Reg ⊕ X
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev key {X : Type} : Key X := .inl .key
private abbrev work {X : Type} : Key X := .inl .work
private abbrev tmp {X : Type} : Key X := .inl .scratch
private abbrev out {X : Type} : Key X := .inl .output

def state {X : Type} (base : X → List Sym) (s q w r : List Sym) : Key X → List Sym
  | .inl .input => s
  | .inl .key => q
  | .inl .work => w
  | .inl .scratch => []
  | .inl .output => r
  | .inr k => base k

variable {X : Type} [DecidableEq X]

def body : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (copyProg key work tmp) (compareProg inp work out))

def loop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) body

private theorem one (base : X → List Sym) (a n : ℕ) (s r : List Sym) :
    ∃ k ≤ 3*a + 9*n + 24,
      body.Exec (state base (.cons :: digits a s) (digits n []) [] r)
        (state base s (digits n []) [] ((if a = n then Sym.one else .stop)::r)) k := by
  let q := digits n []
  have pop := (stack_basic_macros inp (state base (.cons :: digits a s) q [] r)).2.1
  have h₁ : Function.update (state base (.cons :: digits a s) q [] r) inp (digits a s) =
        state base (digits a s) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a s)) 1 at pop
  rw [h₁] at pop
  have cp := stack_copy key work tmp (by simp [key,work]) (by simp [key,tmp]) (by simp [work,tmp])
    (state base (digits a s) q [] r) rfl
  have h₂ : Function.update (state base (digits a s) q [] r) work (q ++ []) =
        state base (digits a s) q q r := by
    rw [List.append_nil]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (copyProg key work tmp).Exec _ (Function.update _ work (q ++ [])) (6*q.length+3) at cp
  rw [h₂] at cp
  let base' := state base s q [] r
  obtain ⟨k,hk,hcmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work])
    (by simp [inp,out]) (by simp [work,out]) base' a n s []
  have ea : fields inp work base' (digits a s) q = state base (digits a s) q q r := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  let flag := if a = n then Sym.one else .stop
  have eb : fields inp work (Function.update base' out (flag::base' out)) s [] =
        state base s q [] (flag::r) := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  rw [ea,eb] at hcmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq cp hcmp)⟩
  simp [q,digits] at *
  omega

def bit (n a : ℕ) : Sym := if a = n then .one else .stop

/-- One flag per input vertex, in reverse order. The subprogram preserves
the comparison key and all stacks external to the scan. -/
theorem vertexTests (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s r : List Sym) :
    ∃ k ≤ (9*n+28)*xs.length + 3*xs.sum + 1,
      loop.Exec (state base (Code.code xs ++ s) (digits n []) [] r)
        (state base (.nil::s) (digits n []) [] ((xs.map (bit n)).reverse ++ r)) k := by
  induction xs generalizing r with
  | nil =>
    refine ⟨1,by simp,?_⟩
    exact StackProg.Exec.loopFalse (by rfl)
  | cons a xs ih =>
    have ec : Code.code (a::xs) ++ s = Sym.cons :: digits a (Code.code xs ++ s) := by
      change ((a::xs).flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc]
      change _ = Sym.cons :: (List.replicate a Sym.one ++ Sym.stop :: _)
      simp only [show Code.code a = List.replicate a Sym.one ++ [.stop] from rfl,show Code.code xs = xs.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,List.append_assoc,List.singleton_append,List.nil_append]
    obtain ⟨j,hj,bodyRun⟩ := one base a n (Code.code xs ++ s) r
    obtain ⟨k,hk,tailRun⟩ := ih (bit n a :: r)
    have step := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) bodyRun tailRun
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    · rw [ec]
      simpa only [loop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using step

theorem found_iff (xs : List ℕ) (n : ℕ) :
    Sym.one ∈ (xs.map (bit n)).reverse ↔ n ∈ xs := by
  simp [bit,List.mem_map]

/-- Discard failed comparisons until a successful flag or the end is reached. -/
def findMatch : StackProg (Key X) Sym :=
  .loop (fun h => decide (h out = some .stop)) (popProg out)

def membership : StackProg (Key X) Sym := .seq loop findMatch

theorem find_exec (base : X → List Sym) (s q r : List Sym) :
    ∃ t k, k ≤ 3*r.length+1 ∧
      findMatch.Exec (state base s q [] r) (state base s q [] t) k ∧
      t = r.dropWhile (· == Sym.stop) := by
  induction r with
  | nil => exact ⟨[],1,by simp,StackProg.Exec.loopFalse (by rfl),rfl⟩
  | cons a r ih =>
    by_cases h : a = .stop
    · subst a
      obtain ⟨t,k,hk,hr,ht⟩ := ih
      have hp := (stack_basic_macros out (state base s q [] (.stop::r))).2.1
      have e : Function.update (state base s q [] (.stop::r)) out r = state base s q [] r := by
        funext u; rcases u with u | u; · cases u <;> rfl
        rfl
      change (popProg out).Exec _ (Function.update _ out r) 1 at hp
      rw [e] at hp
      have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h out = some .stop))
        (by rfl) hp hr
      exact ⟨t,_,by simp only [List.length_cons] <;> omega,run,by simpa using ht⟩
    · exact ⟨a::r,1,by omega,StackProg.Exec.loopFalse (by simpa [state,out] using h),by simp [h]⟩

theorem membership_bounded (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      t.length ≤ xs.length ∧ (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨j,hj,hr⟩ := vertexTests base xs n s []
  simp only [List.append_nil] at hr
  obtain ⟨t,k,hk,hs,ht⟩ := find_exec base (.nil::s) (digits n []) ((xs.map (bit n)).reverse)
  refine ⟨t,_,?_,StackProg.Exec.seq hr hs,?_,?_⟩
  · simp only [List.length_reverse,List.length_map] at hk
    rw [show 9*n+31 = (9*n+28)+3 by omega,Nat.add_mul]
    omega
  · have sub (l : List Sym) : (l.dropWhile (· == Sym.stop)).length ≤ l.length := by
      induction l with
      | nil => simp
      | cons a l ih => cases a <;> simp_all <;> omega
    rw [ht]
    simpa using sub ((xs.map (bit n)).reverse)
  · have detect (r : List Sym) (h : ∀ a ∈ r, a = .one ∨ a = .stop) :
        (r.dropWhile (· == Sym.stop)).head? = some .one ↔ Sym.one ∈ r := by
      induction r with
      | nil => simp
      | cons a r ih =>
        have hr' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        rcases h a (by simp) with rfl | rfl <;> simp [hr']
    rw [ht,detect,found_iff]
    intro a ha
    simp only [List.mem_reverse,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    by_cases e : b = n <;> simp [bit,e]

theorem membership_exec (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨t,k,hk,he,_,ht⟩ := membership_bounded base xs n s
  exact ⟨t,k,hk,he,ht⟩

end VHC.MemberScan


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
variable {X : Type} [DecidableEq X]
private abbrev i : Key X := .inl .input
private abbrev q : Key X := .inl .key
private abbrev z : Key X := .inl .scratch
private abbrev o : Key X := .inl .output

def record (dst : X) : StackProg (Key X) Sym :=
  .act fun h j => if j = .inr dst then
    .push (if h o = some .one then .one else .stop) else .keep

def probe (vertices query dst : X) : StackProg (Key X) Sym :=
  .seq (copyProg (.inr vertices) i z) <| .seq (copyProg (.inr query) q z) <|
  .seq membership <| .seq (record dst) <| .seq (clearProg i) <| .seq (clearProg q) (clearProg o)

theorem probe_exec (vertices query dst : X) (base : X → List Sym)
    (xs : List ℕ) (n : ℕ) (hv : base vertices = Code.code xs) (hq : base query = Code.code n) :
    let bit := if n ∈ xs then Sym.one else Sym.stop
    ∃ k ≤ (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32,
      (probe vertices query dst).Exec (state base [] [] [] [])
        (state (Function.update base dst (bit :: base dst)) [] [] [] []) k := by
  let s := state base [] [] [] []
  have a := stack_copy (.inr vertices) i z (by simp [i]) (by simp [z]) (by simp [i,z]) s (by rfl)
  have e₁ : Function.update s i (s (.inr vertices) ++ s i) = state base (Code.code xs) [] [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s,state,i,Function.update,hv]
    · rfl
  rw [e₁] at a
  let s' := state base (Code.code xs) [] [] []
  have b := stack_copy (.inr query) q z (by simp [q]) (by simp [z]) (by simp [q,z]) s' (by rfl)
  have e₂ : Function.update s' q (s' (.inr query) ++ s' q) = state base (Code.code xs) (digits n []) [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s',state,q,Function.update,hq] <;> rfl
    · rfl
  rw [e₂] at b
  obtain ⟨t,k,hk,hm,ht,hit⟩ := membership_bounded base xs n []
  simp only [List.append_nil] at hm
  let base' := Function.update base dst ((if n ∈ xs then Sym.one else .stop)::base dst)
  let mid := state base [.nil] (digits n []) [] t
  have recd : (record dst).Exec mid (state base' [.nil] (digits n []) [] t) 1 := by
    unfold record
    convert StackProg.Exec.act _ mid using 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases e : j = dst <;> simp_all [mid,base',state,o,StackProg.applyAct,StackAct.apply,Function.update]
  have ci := (stack_basic_macros i (state base' [.nil] (digits n []) [] t)).2.2
  have cq := (stack_basic_macros q (state base' [] (digits n []) [] t)).2.2
  have co := (stack_basic_macros o (state base' [] [] [] t)).2.2
  have ei : Function.update (state base' [.nil] (digits n []) [] t) i [] = state base' [] (digits n []) [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eq : Function.update (state base' [] (digits n []) [] t) q [] = state base' [] [] [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eo : Function.update (state base' [] [] [] t) o [] = state base' [] [] [] [] := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  rw [ei] at ci
  rw [eq] at cq
  rw [eo] at co
  have run := StackProg.Exec.seq a (.seq b (.seq hm (.seq recd (.seq ci (.seq cq co)))))
  refine ⟨_,?_,run⟩
  change 6*(base vertices).length+3+1+(6*(base query).length+3+1+(k+1+(1+1+(3*1+1+1+(3*(digits n []).length+1+1+(3*t.length+1)))))) ≤ _
  rw [hv,hq,show Code.code n = digits n [] from rfl]
  simp only [digits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.add_mul] at *
  omega

end VHC.MemberScan


namespace VHC.MemberScan
open CookPvsNP
variable {X : Type} [DecidableEq X]

private def flag (b : Bool) : Sym := if b then .one else .stop

-- The constant side of the short circuit replaces the second bit.
private def overwrite (s : X) (b : Bool) : StackProg (Key X) Sym :=
  .seq (popProg (.inr s)) (.seq (popProg (.inr s)) (pushProg (.inr s) (flag b)))

def combine (s : X) (b : Bool) : StackProg (Key X) Sym :=
  .branch (fun h => decide (h (.inr s) = some (flag b))) (overwrite s b) (popProg (.inr s))

private def idle (base : X → List Sym) := state base [] [] [] []

private theorem pop_flag (dst : X) (base : X → List Sym) (s : List Sym) (a : Sym) :
    (popProg (Sum.inr dst : Key X)).Exec (idle (Function.update base dst (a::s)))
      (idle (Function.update base dst s)) 1 := by
  have h := (stack_basic_macros (Sum.inr dst : Key X) (idle (Function.update base dst (a::s)))).2.1
  convert h using 1
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases e : j = dst <;> simp_all [idle,state,Function.update]

private theorem push_flag (dst : X) (base : X → List Sym) (s : List Sym) (a : Sym) :
    (pushProg (Sum.inr dst : Key X) a).Exec (idle (Function.update base dst s))
      (idle (Function.update base dst (a::s))) 1 := by
  have h := (stack_basic_macros (Sum.inr dst : Key X) (idle (Function.update base dst s))).1 a
  convert h using 1
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases e : j = dst <;> simp_all [idle,state,Function.update]

theorem combine_exec (dst : X) (b a c : Bool) (base : X → List Sym) (s : List Sym) :
    ∃ k ≤ 6, (combine dst b).Exec
      (idle (Function.update base dst (flag a :: flag c :: s)))
      (idle (Function.update base dst (flag (if a = b then b else c) :: s))) k := by
  have h := pop_flag dst base (flag c :: s) (flag a)
  by_cases e : a = b
  · subst a
    simp only [if_pos rfl]
    exact ⟨6,by decide,StackProg.Exec.branchTrue (by simp [idle,state]) (.seq h
      (.seq (pop_flag dst base s (flag c)) (push_flag dst base s (flag b))))⟩
  · have diff : flag a ≠ flag b := by cases a <;> cases b <;> simp_all [flag]
    simp only [if_neg e]
    exact ⟨2,by decide,StackProg.Exec.branchFalse (by simp [idle,state,diff]) h⟩



/-- A predicate pushes its answer onto one register, restores its work
registers, and preserves every other field. The bound is independent of the
previous answers on the destination stack. -/
def Pushes (P : StackProg (Key X) Sym) (base : X → List Sym) (dst : X) (value : Bool) (time : ℕ) :=
  ∀ s : List Sym, ∃ k ≤ time, P.Exec (idle (Function.update base dst s))
    (idle (Function.update base dst (flag value :: s))) k

def probeCost (xs : List ℕ) (n : ℕ) :=
  (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32

theorem probe_pushes (vertices query dst : X) (base : X → List Sym)
    (vs : List ℕ) (n : ℕ) (hv : base vertices = Code.code vs) (hq : base query = Code.code n)
    (hvd : vertices ≠ dst) (hqd : query ≠ dst) :
    Pushes (probe vertices query dst) base dst (decide (n ∈ vs)) (probeCost vs n) := by
  intro s
  obtain ⟨k,hk,he⟩ := probe_exec vertices query dst (Function.update base dst s) vs n
    (by simp [hvd,hv]) (by simp [hqd,hq])
  exact ⟨k,hk,by simpa [idle,flag,Function.update_idem] using he⟩

def join (dst : X) (b : Bool) (P Q : StackProg (Key X) Sym) : StackProg (Key X) Sym :=
  .seq P (.seq Q (combine dst b))

theorem join_pushes {P Q : StackProg (Key X) Sym} {base : X → List Sym} {dst : X}
    {x y : Bool} {t u : ℕ} (b : Bool) (hp : Pushes P base dst x t) (hq : Pushes Q base dst y u) :
    Pushes (join dst b P Q) base dst (if y = b then b else x) (t+u+8) := by
  intro s
  obtain ⟨i,hi,pe⟩ := hp s
  obtain ⟨j,hj,qe⟩ := hq (flag x :: s)
  obtain ⟨k,hk,ce⟩ := combine_exec dst b y x base s
  exact ⟨_,by omega,StackProg.Exec.seq pe (.seq qe ce)⟩

def allowed (v u a b dst : X) : StackProg (Key X) Sym :=
  let member := fun z => join dst true (probe v z dst) (probe u z dst)
  join dst false (member a) (member b)

theorem allowed_pushes (v u a b dst : X) (base : X → List Sym) (V U : List ℕ) (A B : ℕ)
    (hv : base v = Code.code V) (hu : base u = Code.code U)
    (ha : base a = Code.code A) (hb : base b = Code.code B)
    (vd : v ≠ dst) (ud : u ≠ dst) (ad : a ≠ dst) (bd : b ≠ dst) :
    Pushes (allowed v u a b dst) base dst (decide (A ∈ V ++ U ∧ B ∈ V ++ U))
      ((probeCost V A + probeCost U A + 8) + (probeCost V B + probeCost U B + 8) + 8) := by
  have first := join_pushes true (probe_pushes v a dst base V A hv ha vd ad)
    (probe_pushes u a dst base U A hu ha ud ad)
  have second := join_pushes true (probe_pushes v b dst base V B hv hb vd bd)
    (probe_pushes u b dst base U B hu hb ud bd)
  have both := join_pushes false first second
  have truth : decide (A ∈ V ++ U ∧ B ∈ V ++ U) =
      (if (if decide (B ∈ U) = true then true else decide (B ∈ V)) = false then false
       else if decide (A ∈ U) = true then true else decide (A ∈ V)) := by
    by_cases h₁ : A ∈ V <;> by_cases h₂ : A ∈ U <;>
      by_cases h₃ : B ∈ V <;> by_cases h₄ : B ∈ U <;> simp [h₁,h₂,h₃,h₄]

  rw [truth]
  exact both

end VHC.MemberScan


namespace VHC.UniqueScan
open CookPvsNP

inductive Cell where
  | stream | scratch | current | seen | test | emitted
  deriving DecidableEq
open Cell
private abbrev S := Cell → List Sym

private def regs (w a vs ans acc : List Sym) : S
  | .stream => w | .scratch => [] | .current => a | .seen => vs | .test => ans | .emitted => acc

private def readNat : StackProg Cell Sym :=
  .seq (popProg stream) (CutField.cut stream scratch current .stop)

private theorem read_exec (w vs acc : List Sym) (a : ℕ) :
    readNat.Exec (regs (.cons :: Code.code a ++ w) [] vs [] acc)
      (regs w (Code.code a) vs [] acc) (6*a+10) := by
  let src := regs (.cons :: Code.code a ++ w) [] vs [] acc
  let t := regs (Code.code a ++ w) [] vs [] acc
  have pop := (stack_basic_macros stream src).2.1
  have e : Function.update src stream (src stream).tail = t := by funext j; cases j <;> rfl
  rw [e] at pop
  have cut := CutField.cut_at stream scratch current (by decide) (by decide) (by decide)
    t .stop (List.replicate a .one) (by simp) w (by simp [t,regs,Code.code,List.append_assoc]) rfl
  have f : Function.update (Function.update t stream w) current
      (List.replicate a .one ++ .stop :: t current) = regs w (Code.code a) vs [] acc := by
    funext j; cases j <;> rfl
  rw [f,List.length_replicate] at cut
  rw [show 6*a+10 = 1+1+(6*a+8) by omega]
  exact .seq pop cut

/-- Add the element to the dictionary in forward unary encoding, while
emitting it in reverse to a separate stack that preserves the input order. -/
private def insertProg : StackProg Cell Sym :=
  .seq (copyProg current seen scratch)
    (.seq (.act (fun _ j => if j = seen ∨ j = emitted then .push .cons else .keep))
      (transferProg current (fun j => decide (j = emitted))))

private theorem insert_exec (w acc : List Sym) (a : ℕ) (xs : List ℕ) :
    insertProg.Exec (regs w (Code.code a) (Code.code xs) [] acc)
      (regs w [] (Code.code (a::xs)) [] ((Sym.cons :: Code.code a).reverse ++ acc))
      (9*(Code.code a).length+7) := by
  let ca := Code.code a
  let vs := Code.code xs
  let src := regs w ca vs [] acc
  let t := regs w ca (ca++vs) [] acc
  let t' := regs w ca (.cons :: ca++vs) [] (.cons::acc)
  have cp := stack_copy current seen scratch (by decide) (by decide) (by decide) src rfl
  have ec : Function.update src seen (src current ++ src seen) = t := by funext j; cases j <;> rfl
  rw [ec] at cp
  have hmark : (StackProg.act (fun (_ : Cell → Option Sym) j =>
      if j = seen ∨ j = emitted then .push .cons else .keep)).Exec t t' 1 := by
    convert StackProg.Exec.act _ t using 1
    funext j; cases j <;> rfl
  have tr := stack_transfer current (fun j => decide (j=emitted)) t'
  have item : Code.code (a::xs) = Sym.cons :: ca ++ vs := by simp [ca,vs,Code.code,List.append_assoc]
  have et : transferStore current (fun j => decide (j=emitted)) t' =
      regs w [] (Code.code (a::xs)) [] ((Sym.cons :: Code.code a).reverse ++ acc) := by
    funext j; cases j <;> simp [t',regs,transferStore,ca,item,List.append_assoc]
  rw [et] at tr
  change (copyProg ..).Exec _ _ (6*ca.length+3) at cp
  change (transferProg ..).Exec _ _ (3*ca.length+1) at tr
  rw [show 9*(Code.code a).length+7 = 6*ca.length+3+1+(1+1+(3*ca.length+1)) by dsimp [ca] <;> omega]
  exact .seq cp (.seq hmark tr)

private def full (t : S) : MemberScan.Key Cell → List Sym := Sum.elim (fun _ => []) t

private theorem lift_exec {p : StackProg Cell Sym} {s t : S} {n} (h : p.Exec s t n) :
    (StackFrame.right p).Exec (full s) (full t) n := StackFrame.right_exec _ h

private def step : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right readNat) <| .seq (MemberScan.probe seen current test) <|
    .branch (fun h => decide (h (.inr test) = some .one))
      (StackFrame.right (.seq (popProg test) (clearProg current)))
      (StackFrame.right (.seq (popProg test) insertProg))

private def stepCost (xs : List ℕ) (a : ℕ) := MemberScan.probeCost xs a + 16*a+40

private theorem step_exec (w acc : List Sym) (a : ℕ) (xs : List ℕ) :
    ∃ n ≤ stepCost xs a, step.Exec
      (full (regs (.cons :: Code.code a ++ w) [] (Code.code xs) [] acc))
      (full (if a ∈ xs then regs w [] (Code.code xs) [] acc else
        regs w [] (Code.code (a::xs)) [] ((Sym.cons :: Code.code a).reverse ++ acc))) n := by
  let base := regs w (Code.code a) (Code.code xs) [] acc
  let flag := if decide (a ∈ xs) then Sym.one else .stop
  let mark := regs w (Code.code a) (Code.code xs) [flag] acc
  have read := lift_exec (read_exec w (Code.code xs) acc a)
  obtain ⟨i,hi,hm⟩ := MemberScan.probe_pushes seen current test base xs a rfl rfl (by decide) (by decide) []
  have probe : (MemberScan.probe seen current test).Exec (full base) (full mark) i := by
    convert hm using 1 <;> funext j <;> rcases j with j | j
    all_goals cases j <;> rfl
  have pop := (stack_basic_macros test mark).2.1
  have ep : Function.update mark test (mark test).tail = base := by funext j; cases j <;> rfl
  rw [ep] at pop
  have len : (Code.code a).length = a+1 := by simp [Code.code]
  by_cases ha : a ∈ xs
  · rw [if_pos ha]
    have clr := stack_transfer current (fun _ => false) base
    have ec : transferStore current (fun _ => false) base = regs w [] (Code.code xs) [] acc := by
      funext j; cases j <;> rfl
    rw [ec] at clr
    change (clearProg current).Exec _ _ (3*(Code.code a).length+1) at clr
    refine ⟨_,?_,StackProg.Exec.seq read (.seq probe (.branchTrue (by simp [full,mark,regs,flag,ha])
      (lift_exec (.seq pop clr))))⟩
    unfold stepCost <;> omega
  · rw [if_neg ha]
    refine ⟨_,?_,StackProg.Exec.seq read (.seq probe (.branchFalse (by simp [full,mark,regs,flag,ha])
      (lift_exec (.seq pop (insert_exec w acc a xs)))))⟩
    unfold stepCost <;> omega

/-- The first occurrences in the stream which are absent from the initial dictionary. -/
def kept (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a::xs => if a ∈ seen then kept seen xs else a :: kept (a::seen) xs

private def payload (xs : List ℕ) := xs.flatMap (fun u => Sym.cons :: Code.code u)
private def size (xs : List ℕ) := xs.sum + 2*xs.length
private theorem size_cons (a : ℕ) (xs : List ℕ) : size (a::xs) = a+2+size xs := by
  simp [size] <;> omega
private theorem len_code (xs : List ℕ) : (Code.code xs).length = size xs + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e : Code.code (a::xs) = Sym.cons :: Code.code a ++ Code.code xs := by
      simp [Code.code,List.append_assoc]
    have hn : (Code.code a).length = a+1 := by simp [Code.code]
    simp only [e,size_cons,List.length_append,List.length_cons,ih,hn] <;> omega

private def running (h : MemberScan.Key Cell → Option Sym) := decide (h (.inr stream) = some .cons)
private def loop : StackProg (MemberScan.Key Cell) Sym := .loop running step

private theorem one_bound (seen xs : List ℕ) (a M : ℕ) (h : size seen + size (a::xs) ≤ M) :
    stepCost seen a + 2 ≤ 100*(M+1)^2 := by
  rw [size_cons] at h
  have hl : seen.length ≤ M := by unfold size at h <;> omega
  have ha : a ≤ M := by omega
  have hv : size seen ≤ M := by omega
  have hs : seen.sum ≤ M := by unfold size at h <;> omega
  have prod := Nat.mul_le_mul ha hl
  have mon : M ≤ M*M+M := by omega
  unfold stepCost MemberScan.probeCost
  rw [len_code]
  simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

/-- A bounded execution on a complete encoded list, with arbitrary initial
dictionary and arbitrary suffix below the list terminator. -/
theorem scan_exec (seen xs : List ℕ) (tail acc : List Sym) (M : ℕ)
    (bound : size seen + size xs ≤ M) :
    ∃ n ≤ 100*(M+1)^2*xs.length+1, loop.Exec
      (full (regs (Code.code xs++tail) [] (Code.code seen) [] acc))
      (full (regs (.nil::tail) [] (Code.code ((kept seen xs).reverse ++ seen)) []
        ((payload (kept seen xs)).reverse ++ acc))) n := by
  induction xs generalizing seen acc with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa [kept,payload,loop,Code.code] using (StackProg.Exec.loopFalse (p := step)
      (s := full (regs (.nil::tail) [] (Code.code seen) [] acc))
      (test := running) (by rfl))
  | cons a xs ih =>
    have ec : Code.code (a::xs) ++ tail = Sym.cons :: Code.code a ++ (Code.code xs ++ tail) := by
      simp [Code.code,List.append_assoc]
    rw [ec]
    have hc := one_bound seen xs a M bound
    rw [size_cons] at bound
    obtain ⟨n,hn,st⟩ := step_exec (Code.code xs++tail) acc a seen
    by_cases ha : a ∈ seen
    · rw [if_pos ha] at st
      obtain ⟨m,hm,rest⟩ := ih seen acc (by omega)
      have run := StackProg.Exec.loopTrue (test := running)
        (by rfl) st rest
      refine ⟨1+n+1+m,?_,?_⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega
      · simpa [loop,kept,ha] using run
    · rw [if_neg ha] at st
      obtain ⟨m,hm,rest⟩ := ih (a::seen) ((Sym.cons :: Code.code a).reverse ++ acc)
        (by rw [size_cons] <;> omega)
      have run := StackProg.Exec.loopTrue (test := running)
        (by rfl) st rest
      refine ⟨1+n+1+m,?_,?_⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega
      · simpa [loop,kept,ha,payload,List.append_assoc] using run

private theorem loop_eq (xs seen : List ℕ) :
    List.eraseDupsBy.loop (· == ·) xs seen = seen.reverse ++ kept seen xs := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDupsBy.loop,kept]
  | cons a xs ih =>
    by_cases ha : a ∈ seen
    · have h : seen.any (a == ·) = true := List.any_eq_true.mpr ⟨a,ha,by simp⟩
      simp [List.eraseDupsBy.loop,h,kept,ha,ih]
    · have h : seen.any (a == ·) = false := by
        cases e : seen.any (a == ·) with
        | false => rfl
        | true =>
          obtain ⟨u,hu,he⟩ := List.any_eq_true.mp e
          simp at he; exact False.elim (ha (he ▸ hu))
      simp [List.eraseDupsBy.loop,h,kept,ha,ih,List.append_assoc]

private theorem filter_kept (xs seen skip ext : List ℕ)
    (hm : ∀ u, u ∈ ext ↔ u ∈ seen ∨ u ∈ skip) :
    kept ext xs = (kept seen xs).filter (fun u => !(skip.contains u)) := by
  induction xs generalizing seen ext with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ∈ seen
    · have he := (hm a).mpr (Or.inl ha)
      simpa [kept,ha,he] using ih seen ext hm
    · by_cases hs : a ∈ skip
      · have he := (hm a).mpr (Or.inr hs)
        have h := ih (a::seen) ext (by intro u; rw [hm]; simp; grind)
        simpa [kept,ha,hs,he] using h
      · have he : a ∉ ext := fun q => ((hm a).mp q).elim ha hs
        have h := ih (a::seen) (a::ext) (by intro u; simp [hm]; tauto)
        simp [kept,ha,hs,he,h]

theorem kept_eq_normalized (skip xs : List ℕ) :
    kept skip xs = xs.eraseDups.filter (fun u => !(skip.contains u)) := by
  have base : xs.eraseDups = kept [] xs := by
    simpa [List.eraseDups,List.eraseDupsBy] using loop_eq xs []
  rw [base]; exact filter_kept xs [] skip skip (by simp)

instance : Fintype Cell where
  elems := {.stream,.scratch,.current,.seen,.test,.emitted}
  complete := by intro j; cases j <;> simp

private theorem no_nil (xs : List ℕ) : Sym.nil ∉ payload xs := by
  induction xs with
  | nil => simp [payload]
  | cons a xs ih =>
    simp [payload,Code.code] at ih ⊢

private def prepare : StackProg Cell Sym := CutField.cut stream scratch seen .nil

private def finish : StackProg Cell Sym := .seq (pushProg scratch .nil)
  (transferProg emitted (fun j => decide (j=scratch)))

private def machine : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right prepare) (.seq loop (StackFrame.right finish))

def normalized (x : List ℕ × List ℕ) := x.2.eraseDups.filter (fun u => !(x.1.contains u))

theorem machine_run (skip xs : List ℕ) :
    let w := Code.code (skip,xs)
    ∃ t n, machine.Exec (fun j => if j = .inr stream then w else []) t n ∧
      t (.inr scratch) = Code.code (normalized (skip,xs)) ∧ n ≤ 125*(w.length+1)^3 := by
  let w := Code.code (skip,xs)
  let M := size skip + size xs
  let vs := Code.code skip
  let inw := Code.code xs
  let out := kept skip xs
  have outEQ : out = normalized (skip,xs) := kept_eq_normalized skip xs
  have cs (l : List ℕ) : Code.code l = payload l ++ [.nil] := rfl
  have plen (l : List ℕ) : (payload l).length = size l := by
    have h := len_code l; rw [cs] at h; simp at h <;> omega
  have sub (ss l : List ℕ) : (kept ss l).Sublist l := by
    induction l generalizing ss with
    | nil => exact .slnil
    | cons a l ih =>
      by_cases ha : a ∈ ss
      · simpa [kept,ha] using (ih ss).cons a
      · simpa [kept,ha] using (ih (a::ss)).cons_cons a
  have outSize : size out ≤ size xs := by
    have h := (sub skip xs).flatMap (fun a => Sym.cons :: Code.code a)
    rw [← plen,← plen]; exact h.length_le
  have lengthW : w.length = M+2 := by
    change (Code.code skip ++ Code.code xs).length = _
    rw [List.length_append,len_code,len_code]; dsimp [M] <;> omega
  let src := regs w [] [] [] []
  have cut := CutField.cut_at stream scratch seen (by decide) (by decide) (by decide) src .nil
    (payload skip) (no_nil skip) inw (by simp [src,w,regs,Code.code,payload,List.append_assoc,inw]) rfl
  have ec : Function.update (Function.update src stream inw) seen
      (payload skip ++ .nil :: src seen) = regs inw [] vs [] [] := by funext j; cases j <;> rfl
  rw [ec,plen] at cut
  obtain ⟨n,hn,scan⟩ := scan_exec skip xs [] [] M (by rfl)
  simp only [List.append_nil] at scan
  let mid := regs [.nil] [] (Code.code (out.reverse++skip)) [] (payload out).reverse
  have push := (stack_basic_macros scratch mid).1 Sym.nil
  let t := Function.update mid scratch [Sym.nil]
  change (pushProg scratch Sym.nil).Exec mid t 1 at push
  have tr := stack_transfer emitted (fun j => decide (j=scratch)) t
  have l : (t emitted).length = size out := by simpa [t,mid,regs] using plen out
  rw [l] at tr
  have result := StackProg.Exec.seq (lift_exec cut)
    (.seq scan (lift_exec (.seq push tr)))
  have inp : full src = fun j => if j = .inr stream then w else [] := by
    funext j; rcases j with j | j <;> cases j <;> rfl
  rw [inp] at result
  refine ⟨_,_,result,?_,?_⟩
  · change (t emitted).reverse ++ t scratch = _
    simp [t,mid,regs,outEQ,cs]
  · have hs : size skip ≤ M := Nat.le_add_right .. 
    have hx : size xs ≤ M := Nat.le_add_left ..
    have hL : xs.length ≤ M := by unfold size at hx <;> omega
    have hp := Nat.mul_le_mul_left (100*(M+1)^2) hL
    change 6*size skip+8+1+(n+1+(1+1+(3*size out+1))) ≤ 125*(w.length+1)^3
    rw [lengthW]; simp only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega

/-- Stable normalization of the addition pool is computable in the official
Cook model on every raw input, including malformed pair encodings. -/
theorem polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : List ℕ × List ℕ, f (Code.code x) = Code.code (normalized x)) ∧
      ∀ w, (¬ ∃ x : List ℕ × List ℕ, w = Code.code x) → f w = [] :=
  StackGuard.compile_codes (.inr stream) (.inr scratch) (by decide) machine
    (fun x => Code.code (normalized x)) 125 3 (fun ⟨xs,ys⟩ => machine_run xs ys)

end VHC.UniqueScan


namespace VHC.YoungControl.NormalizeGraph
open CookPvsNP EncodedPair CutField

def normalize (x : MemberAddInput) : MemberAddInput :=
  let old := x.1.eraseDups
  (old, x.2.1.eraseDups.filter (fun u => !(old.contains u)),x.2.2.1,x.2.2.2.1,x.2.2.2.2)

def field (o : Wire) (x : MemberAddInput) :=
  splitStore x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 [] o

theorem projection (o : Wire) (ho : o ≠ .input) : Computes (field o) := by
  apply StackGuard.compile_codes Wire.input o ho splitGraph _ 16 1
  rintro ⟨V,U,E,k,v⟩
  have h := splitGraph_exec V U E k v []
  simp only [List.append_nil] at h
  exact ⟨_,_,h,rfl,by simp only [pow_one,Nat.mul_add,Nat.mul_one] <;> omega⟩

private theorem nilCode : Computes (fun _ : MemberAddInput => [Sym.nil]) := by
  apply StackGuard.compile_codes false true (by decide) (pushProg true .nil) _ 1 0
  intro x
  have h := (stack_basic_macros true (fun j => if j=false then Code.code x else ([] : List Sym))).1 Sym.nil
  exact ⟨_,_,h,rfl,by simp⟩

private theorem pair_ne (x : List ℕ × List ℕ) : Code.code x ≠ [] := by
  rcases x with ⟨a,b⟩
  simp [Code.code]

/-- Compute the normalized registered list and the deduplicated, disjoint addition pool,
preserving the original edges, budget, and preferred vertex. -/
theorem polytime : Computes (fun x => Code.code (normalize x)) := by
  let V := fun x : MemberAddInput => x.1
  let U := fun x : MemberAddInput => x.2.1
  let old := fun x : MemberAddInput => (V x).eraseDups
  let pool := fun x : MemberAddInput => UniqueScan.normalized (old x,U x)
  have reg : Computes (fun x => Code.code (V x)) := projection .registered (by decide)
  have avail : Computes (fun x => Code.code (U x)) := projection .pool (by decide)
  have vu : Computes (fun x => Code.code (([] : List ℕ),V x)) := parallel nilCode reg
  have hOld := chain (F := fun x => (([] : List ℕ),V x)) vu UniqueScan.polytime pair_ne
  have oh : Computes (fun x => Code.code (old x)) := by
    simpa [UniqueScan.normalized,old] using hOld
  have ou : Computes (fun x => Code.code (old x,U x)) := parallel oh avail
  have ph : Computes (fun x => Code.code (pool x)) :=
    chain (F := fun x => (old x,U x)) ou UniqueScan.polytime pair_ne
  exact parallel oh (parallel ph (parallel (projection .edges (by decide))
    (parallel (projection .budget (by decide)) (projection .preferred (by decide)))))

end VHC.YoungControl.NormalizeGraph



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


namespace VHC.YoungControl.SupportCode
open CookPvsNP
open RotatedInterval (Cell store payload interval emit)
open RotatedInterval.Cell

/-- Prefix a fixed word to a register in its original order. -/
def pushWord {K A : Type} [DecidableEq K] (r : K) : List A → StackProg K A
  | [] => .act (fun _ _ => .keep)
  | x::xs => .seq (pushWord r xs) (pushProg r x)

theorem prefix_exec {K A : Type} [DecidableEq K] (r : K) (w : List A) (s : K → List A) :
    (pushWord r w).Exec s (Function.update s r (w ++ s r)) (2*w.length+1) := by
  induction w with
  | nil =>
    simp only [List.nil_append,Function.update_eq_self,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact StackProg.Exec.act (fun (_ : K → Option A) (_ : K) => StackAct.keep) s
  | cons x xs ih =>
    have p := (stack_basic_macros r (Function.update s r (xs ++ s r))).1 x
    simpa [pushWord,Function.update_idem,Nat.mul_succ,Nat.add_assoc] using StackProg.Exec.seq ih p

private def front (special : Bool) : List ℕ := if special then [3,4,0,1] else [3,4]
private def back (special : Bool) : List ℕ := if special then [2] else [0,1,2]
private def five := List.replicate 5 Sym.one

private def machine (special : Bool) : StackProg Cell Sym :=
  .seq (copyProg count high tmp) <| .seq (pushWord high five) <|
  .seq (pushWord output (Code.code (back special))) <| .seq emit (pushWord output (payload (front special)))

theorem polytime (special : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ m : ℕ, f (Code.code m) = Code.code (supportBallot m special)) ∧
      ∀ w, (¬ ∃ m : ℕ, w = Code.code m) → f w = [] := by
  apply StackGuard.compile_codes count output (by decide) (machine special) _ 120 2
  intro m
  let ini := fun j : Cell => if j=count then Code.code m else []
  let mid := store m m []
  have copy := stack_copy count high tmp (by decide) (by decide) (by decide) ini rfl
  have eq : Function.update ini high (ini count ++ ini high) = mid := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eq] at copy
  have hi := prefix_exec high five mid
  have eh : Function.update mid high (five ++ mid high) = store m (5+m) [] := by
    funext j; cases j <;> first | rfl | simp only [five,mid,store,Code.code,List.replicate_add,List.append_assoc,Function.update_self]
  rw [eh] at hi
  let tail := Code.code (back special)
  have bk := prefix_exec output tail (store m (5+m) [])
  have eb : Function.update (store m (5+m) []) output (tail ++ store m (5+m) [] output) =
      store m (5+m) tail := by funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eb] at bk
  obtain ⟨n,hn,run⟩ := RotatedInterval.emit_exec 5 m tail
  have fr := prefix_exec output (payload (front special)) (store 0 5 (payload (interval 5 m) ++ tail))
  have all := StackProg.Exec.seq copy (.seq hi (.seq bk (.seq run fr)))
  refine ⟨_,_,all,?_,?_⟩
  · change Function.update _ output _ output = _
    rw [Function.update_self]
    cases special <;> simp [store,front,back,tail,interval,supportBallot,payload,Code.code,List.append_assoc]
  · have len : (ini count).length=m+1 := by simp [ini,Code.code]
    have len' : (Code.code m).length=m+1 := by simp [Code.code]
    have lf : (payload (front special)).length ≤ 16 := by cases special <;> decide
    have lb : tail.length ≤ 10 := by cases special <;> decide
    rw [len,len']
    change 6*(m+1)+3+1+(2*5+1+1+(2*tail.length+1+1+(n+1+(2*(payload (front special)).length+1)))) ≤ 120*(m+1+1)^2
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at hn ⊢
    omega

end VHC.YoungControl.SupportCode


namespace VHC.EncodedPair
open CookPvsNP
open Cell

def selectWord (z w : List Sym) := match w with
  | .one::xs => xs | .stop::_ => z | _ => []

private def headIs (s : Sym) (h : Cell → Option Sym) := decide (h input = some s)
private def keepTail : StackProg Cell Sym := .seq (popProg input) (copyProg input out rev)
private def selectProg (z : List Sym) : StackProg Cell Sym :=
  .branch (headIs .one) keepTail (.branch (headIs .stop) (YoungControl.SupportCode.pushWord out z) (.act (fun _ _ => .keep)))
private def ini (w : List Sym) (j : Cell) := if j=input then w else []

theorem select_polytime (z : List Sym) : PolyTimeComputable (selectWord z) := by
  obtain ⟨d,hd⟩ := polynomial_absorb 8 1 (2*z.length+8)
  apply stack_program_polytime (selectProg z) input out _ d
  intro w
  have inactive (w : List Sym) (hn : (headIs .one fun j => (ini w j).head?) = false)
      (hs : (headIs .stop fun j => (ini w j).head?) = false) :
      (selectProg z).Exec (ini w) (ini w) 3 := by
    apply StackProg.Exec.branchFalse (n := 2) hn
    apply StackProg.Exec.branchFalse (n := 1) hs
    exact StackProg.Exec.act (fun (_ : Cell → Option Sym) (_ : Cell) => StackAct.keep) _
  have small (w : List Sym) : 3 ≤ w.length^d+d := by
    refine le_trans ?_ (hd w.length); simp only [pow_one] <;> omega
  cases w with
  | nil => exact ⟨_,_,small [],inactive [] rfl rfl,rfl⟩
  | cons a xs =>
    cases a with
    | nil => exact ⟨_,_,small _,inactive (.nil::xs) rfl rfl,rfl⟩
    | cons => exact ⟨_,_,small _,inactive (.cons::xs) rfl rfl,rfl⟩
    | stop =>
      have push := YoungControl.SupportCode.prefix_exec out z (ini (.stop::xs))
      refine ⟨_,1+(1+(2*z.length+1)),le_trans ?_ (hd (xs.length+1)),.branchFalse (by rfl) (.branchTrue (by rfl) push),?_⟩
      · simp only [pow_one] <;> omega
      · simp [ini,selectWord]
    | one =>
      have pop : (popProg input).Exec (ini (.one::xs)) (ini xs) 1 := by
        convert (stack_basic_macros input _).2.1 using 1
        funext j; cases j <;> rfl
      have cp := stack_copy input out rev (by decide) (by decide) (by decide) (ini xs) rfl
      refine ⟨_,1+(1+1+(6*xs.length+3)),le_trans ?_ (hd (xs.length+1)),.branchTrue (by rfl) (.seq pop cp),?_⟩
      · simp only [pow_one] <;> omega
      · simp [ini,selectWord]

theorem guard {α : Type} [Code α] {test : α → Bool} {value : α → List Sym} (fallback : List Sym)
    (check : Computes (fun x => [if test x then Sym.one else .stop])) (body : Computes value) :
    Computes (fun x => if test x then value x else fallback) := by
  obtain ⟨f,hf,yes,no⟩ := parallel check body
  refine ⟨selectWord fallback ∘ f,polyTimeComputable_comp _ _ hf (select_polytime fallback),?_,?_⟩
  · intro x; simp only [Function.comp_apply,yes,List.singleton_append]; cases test x <;> rfl
  · intro w hw; simp [Function.comp_apply,no w hw,selectWord]

private def flipAct (h : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=out then match h input with
    | some .one => .push .stop | some .stop => .push .one | _ => .keep
  else .keep
private def flipWord (w : List Sym) := (StackProg.applyAct flipAct (ini w)) out

private theorem flip_polytime : PolyTimeComputable flipWord := by
  apply stack_program_polytime (.act flipAct) input out _ 1
  intro w; exact ⟨_,1,by omega,StackProg.Exec.act _ _,rfl⟩

theorem choose {α : Type} [Code α] {test : α → Bool} {left right : α → List Sym}
    (check : Computes (fun x => [if test x then Sym.one else .stop]))
    (yes : Computes left) (no : Computes right) :
    Computes (fun x => if test x then left x else right x) := by
  have neg : Computes (fun x => [if !(test x) then Sym.one else .stop]) := by
    obtain ⟨f,hf,fy,fn'⟩ := check
    refine ⟨flipWord ∘ f,polyTimeComputable_comp _ _ hf flip_polytime,?_,?_⟩
    · intro x; simp only [Function.comp_apply,fy]; cases test x <;> rfl
    · intro w hw; simp only [Function.comp_apply,fn' w hw]; rfl
  have h := parallel (guard [] check yes) (guard [] neg no)
  convert h using 2
  rename_i x; cases test x <;> simp

end VHC.EncodedPair


namespace VHC.GateOutput
open CookPvsNP YoungControl
variable {K : Type} [DecidableEq K]

inductive Part (K : Type) where
  | symbol (a : Sym)
  | field (j : K)

def word (st : K → List Sym) : Part K → List Sym
  | .symbol a => [a]
  | .field j => st j

def build (out tmp : K) : List (Part K) → StackProg K Sym
  | [] => .act fun _ _ => .keep
  | .symbol a :: xs => .seq (build out tmp xs) (pushProg out a)
  | .field j :: xs => .seq (build out tmp xs) (copyProg j out tmp)

def safe (out tmp : K) : Part K → Prop
  | .symbol _ => True
  | .field j => j ≠ out ∧ j ≠ tmp

theorem build_exec (out tmp : K) (hot : out ≠ tmp) (xs : List (Part K)) (st : K → List Sym)
    (ht : st tmp = []) (legal : ∀ x ∈ xs, safe out tmp x) :
    ∃ n ≤ 6*(xs.flatMap (word st)).length + 4*xs.length + 1,
      (build out tmp xs).Exec st
        (Function.update st out (xs.flatMap (word st) ++ st out)) n := by
  induction xs with
  | nil =>
    refine ⟨1,by simp,?_⟩
    have h : (StackProg.act fun (_ : K → Option Sym) (_ : K) => StackAct.keep).Exec st st 1 :=
      StackProg.Exec.act _ st
    simpa [build] using h
  | cons x xs ih =>
    obtain ⟨n,hn,h⟩ := ih (fun y hy => legal y (List.mem_cons_of_mem _ hy))
    let t := Function.update st out (xs.flatMap (word st) ++ st out)
    have ht' : t tmp = [] := by simp [t,Ne.symm hot,ht]
    cases x with
    | symbol a =>
      have put := (stack_basic_macros out t).1 a
      have run := StackProg.Exec.seq h put
      refine ⟨n+1+1,by simp [word,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,Function.update_idem] using run
    | field j =>
      have hj := legal (.field j) (by simp)
      obtain ⟨hjo,hjt⟩ := hj
      have cp := stack_copy j out tmp hjo hjt hot t ht'
      have run := StackProg.Exec.seq h cp
      refine ⟨n+1+(6*(t j).length+3),by simp [word,t,hjo,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,hjo,List.append_assoc,Function.update_idem] using run

open Part in
def gateRecipe (v u edges k p a : K) : List (Part K) :=
  [symbol .cons,field a,symbol .cons,symbol .one,field a,field v,field u,
   symbol .cons,field a,symbol .one,field a,symbol .cons,field a,field p,field edges,
   field k,field a]

theorem gateRecipe_word (V U : List ℕ) (E : List (ℕ × ℕ)) (k p a : ℕ)
    (v u edges budget pref fresh : K) (st : K → List Sym)
    (hv : st v = Code.code V) (hu : st u = Code.code U) (he : st edges = Code.code E)
    (hk : st budget = Code.code k) (hp : st pref = Code.code p) (ha : st fresh = Code.code a) :
    (gateRecipe v u edges budget pref fresh).flatMap (word st) =
      Code.code (a::(a+1)::V,U,(a,a+1)::(a,p)::E,k,a) := by
  have natSucc : Code.code (a+1) = Sym.one :: Code.code a := by
    change List.replicate (a+1) Sym.one ++ [.stop] = .one :: (List.replicate a .one ++ [.stop])
    simp [List.replicate_succ]
  have enc {T : Type} [Code T] (x : T) (xs : List T) :
      Code.code (x::xs) = Sym.cons :: Code.code x ++ Code.code xs := by
    change ((x::xs).flatMap (fun y => Sym.cons :: Code.code y) ++ [Sym.nil]) = _
    simp [Code.code,List.append_assoc]
  have pair {T S : Type} [Code T] [Code S] (x : T) (y : S) : Code.code (x,y) = Code.code x ++ Code.code y := rfl
  simp [gateRecipe,word,hv,hu,he,hk,hp,ha,pair,enc,natSucc,List.append_assoc]

end VHC.GateOutput


namespace VHC.GateCalc
open CookPvsNP
variable {α : Type} [Code α]
def initial {K : Type} [DecidableEq K] (i : K) (w : List Sym) (j : K) := if j = i then w else []

structure Source (f : α → List Sym) where
  K : Type
  [fin : Fintype K]
  [decK : DecidableEq K]
  input : K
  output : K
  prog : StackProg K Sym
  coeff : ℕ
  runs : ∀ x : α, ∃ t n, prog.Exec (initial input (Code.code x)) t n ∧ t output = f x ∧
    n + (f x).length ≤ coeff*((Code.code x).length+1)^2

attribute [instance] Source.fin Source.decK

variable {f g : α → List Sym}

/-- Independent evaluations on one input. The two outer registers stay empty
for the final output and its scratch space. -/
def parallel (P : Source f) (Q : Source g) : StackProg (Bool ⊕ (P.K ⊕ Q.K)) Sym :=
  let copy := copyProg (.inr (.inl P.input)) (.inr (.inr Q.input)) (.inl false)
  .seq copy (.seq (StackFrame.right (StackFrame.left P.prog)) (StackFrame.right (StackFrame.right Q.prog)))

def banks (P : Source f) (Q : Source g) (a : P.K → List Sym) (b : Q.K → List Sym) :
    Bool ⊕ (P.K ⊕ Q.K) → List Sym := Sum.elim (fun _ => []) (Sum.elim a b)

theorem parallel_exec (P : Source f) (Q : Source g) (x : α) :
    let w := Code.code x
    ∃ a b n, (parallel P Q).Exec (initial (.inr (.inl P.input)) w) (banks P Q a b) n ∧
      a P.output = f x ∧ b Q.output = g x ∧
      n + (f x).length + (g x).length ≤ (P.coeff+Q.coeff+11)*(w.length+1)^2 := by
  let w := Code.code x
  let s := initial (Sum.inr (Sum.inl P.input) : Bool ⊕ (P.K ⊕ Q.K)) w
  have cp := stack_copy (Sum.inr (Sum.inl P.input)) (Sum.inr (Sum.inr Q.input)) (Sum.inl false)
    (by simp) (by simp) (by simp) s rfl
  have eqs : Function.update s (.inr (.inr Q.input)) (s (.inr (.inl P.input)) ++ s (.inr (.inr Q.input))) =
      banks P Q (initial P.input w) (initial Q.input w) := by
    funext j; rcases j with j | j | j
    · rfl
    · by_cases e : j = P.input <;> simp [s,banks,initial,Function.update,e]
    · by_cases e : j = Q.input <;> simp [s,banks,initial,Function.update,e]
  rw [eqs] at cp
  obtain ⟨a,i,hr,ha,hi⟩ := P.runs x
  obtain ⟨b,j,hs,hb,hj⟩ := Q.runs x
  have p := StackFrame.right_exec (fun _ : Bool => ([] : List Sym))
    (StackFrame.left_exec (initial Q.input w) hr)
  have q := StackFrame.right_exec (fun _ : Bool => ([] : List Sym)) (StackFrame.right_exec a hs)
  refine ⟨a,b,_,StackProg.Exec.seq cp (.seq p q),ha,hb,?_⟩
  have len : (s (.inr (.inl P.input))).length = w.length := by simp [s,initial]
  rw [len]
  change i + (f x).length ≤ P.coeff*(w.length+1)^2 at hi
  change j + (g x).length ≤ Q.coeff*(w.length+1)^2 at hj
  have big : w.length+1 ≤ (w.length+1)^2 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by decide : 1 ≤ 2))
  simp only [Nat.add_mul]
  dsimp only [w] at *
  omega

inductive Mode where
  | append
  | gate (fallback : List Sym)

def Mode.extra : Mode → ℕ
  | .append => 0
  | .gate z => z.length

def Mode.eval : Mode → List Sym → List Sym → List Sym
  | .append, a, b => a ++ b
  | .gate z, a, b => if a.head? = some .one then b else z

private def post (P : Source f) (Q : Source g) : Mode → StackProg (Bool ⊕ (P.K ⊕ Q.K)) Sym
  | .append => GateOutput.build (.inl true) (.inl false)
      [.field (.inr (.inl P.output)),.field (.inr (.inr Q.output))]
  | .gate z => .branch (fun h => decide (h (.inr (.inl P.output)) = some .one))
      (GateOutput.build (.inl true) (.inl false) [.field (.inr (.inr Q.output))])
      (GateOutput.build (.inl true) (.inl false) (z.map GateOutput.Part.symbol))

private theorem finish (P : Source f) (Q : Source g) (m : Mode) (a : P.K → List Sym) (b : Q.K → List Sym) :
    let w := m.eval (a P.output) (b Q.output)
    ∃ t n, (post P Q m).Exec (banks P Q a b) t n ∧ t (.inl true) = w ∧
      n + w.length ≤ 11*((a P.output).length+(b Q.output).length+m.extra+1) := by
  let st := banks P Q a b
  let out : Bool ⊕ (P.K ⊕ Q.K) := .inl true
  let tmp : Bool ⊕ (P.K ⊕ Q.K) := .inl false
  let l : Bool ⊕ (P.K ⊕ Q.K) := .inr (.inl P.output)
  let r : Bool ⊕ (P.K ⊕ Q.K) := .inr (.inr Q.output)
  have build (xs : List (GateOutput.Part (Bool ⊕ (P.K ⊕ Q.K))))
      (h : ∀ x ∈ xs, GateOutput.safe out tmp x) :=
    GateOutput.build_exec out tmp (by simp [out,tmp]) xs st (by rfl) h
  cases m with
  | append =>
    obtain ⟨n,hn,run⟩ := build [.field l,.field r] (by
      intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> simp [GateOutput.safe,l,r,out,tmp])
    simp only [List.flatMap_cons,List.flatMap_nil,GateOutput.word,List.append_nil] at run hn
    refine ⟨_,n,run,?_,?_⟩
    · simp [out,st,banks,l,r,Mode.eval]
    · simp [st,banks,r,l,Mode.eval,Mode.extra,Nat.mul_add] at * <;> omega
  | gate z =>
    by_cases h : (a P.output).head? = some .one
    · obtain ⟨n,hn,run⟩ := build [.field r] (by
        intro x hx; simp only [List.mem_singleton] at hx; subst x; simp [GateOutput.safe,r,out,tmp])
      have ex : (post P Q (.gate z)).Exec st _ (1+n) := StackProg.Exec.branchTrue (by simpa [st,banks] using h) run
      refine ⟨_,_,ex,?_,?_⟩
      · simp [st,banks,out,r,GateOutput.word,Mode.eval,h]
      · simp [st,banks,r,GateOutput.word,Mode.eval,Mode.extra,h,Nat.mul_add] at * <;> omega
    · obtain ⟨n,hn,run⟩ := build (z.map GateOutput.Part.symbol) (by
        intro x hx; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; trivial)
      have eqz : (z.map (GateOutput.Part.symbol (K := Bool ⊕ (P.K ⊕ Q.K)))).flatMap (GateOutput.word st) = z := by
        clear hn run
        induction z with
        | nil => rfl
        | cons c cs ih => simpa [GateOutput.word] using congrArg (c :: ·) ih
      rw [eqz] at run hn
      have ex : (post P Q (.gate z)).Exec st _ (1+n) := StackProg.Exec.branchFalse (by simpa [st,banks] using h) run
      refine ⟨_,_,ex,?_,?_⟩
      · simp [st,banks,out,Mode.eval,h]
      · simp [Mode.eval,Mode.extra,h,Nat.mul_add] at * <;> omega

def combine (m : Mode) (P : Source f) (Q : Source g) : Source (fun x => m.eval (f x) (g x)) where
  K := Bool ⊕ (P.K ⊕ Q.K)
  input := .inr (.inl P.input)
  output := .inl true
  prog := .seq (parallel P Q) (post P Q m)
  coeff := 11*(P.coeff+Q.coeff+11)+11*(m.extra+1)+1
  runs x := by
    obtain ⟨a,b,i,pe,ha,hb,hi⟩ := parallel_exec P Q x
    obtain ⟨t,j,qe,hq,hj⟩ := finish P Q m a b
    rw [ha,hb] at hq hj
    refine ⟨t,_,StackProg.Exec.seq pe qe,hq,?_⟩
    let N := ((Code.code x).length+1)^2
    have hn : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    have extra := Nat.mul_le_mul_left (11*(m.extra+1)+1) hn
    rw [Nat.mul_one] at extra
    change i+(f x).length+(g x).length ≤ (P.coeff+Q.coeff+11)*N at hi
    change _ ≤ (11*(P.coeff+Q.coeff+11)+11*(m.extra+1)+1)*N
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at *
    omega

def symbol (a : Sym) : Source (α := α) (fun _ => [a]) where
  K := Bool
  input := false
  output := true
  prog := pushProg true a
  coeff := 2
  runs x := by
    have h := (stack_basic_macros true (initial false (Code.code x))).1 a
    refine ⟨_,1,h,by simp [initial],?_⟩
    have hpos : 1 ≤ ((Code.code x).length+1)^2 := Nat.one_le_pow _ _ (by omega)
    simp <;> omega

end VHC.GateCalc


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

/-- Consume a unary field from the input stack and prefix its *forward*
encoding on the destination stack, preserving both suffixes. -/
def moveField (i j : K) : StackProg K Sym :=
  .seq (.act (fun _ k => if k = j then .push .stop else .keep))
    (.seq (.loop (fun h => decide (h i = some .one))
        (.act (fun _ k => if k = i then .pop else if k = j then .push Sym.one else .keep)))
      (.act (fun _ k => if k = i then .pop else .keep)))

private theorem moveDigits (i j : K) (hj : i ≠ j) (base : K → List Sym) (n : ℕ) (s t : List Sym) :
    StackProg.Exec (.loop (fun h => decide (h i = some .one))
      (.act (fun _ k => if k = i then .pop else if k = j then .push Sym.one else .keep)))
      (fields i j base (digits n s) t) (fields i j base (.stop :: s) (List.replicate n .one ++ t))
      (3*n+1) := by
  induction n generalizing t with
  | zero => exact StackProg.Exec.loopFalse (by simp [fields,digits])
  | succ n ih =>
    let act := fun (_ : K → Option Sym) k =>
      if k = i then StackAct.pop else if k = j then .push Sym.one else .keep
    have h := StackProg.Exec.act act (fields i j base (digits (n+1) s) t)
    have e : StackProg.applyAct act (fields i j base (digits (n+1) s) t) =
        fields i j base (digits n s) (.one :: t) := by
      funext k
      by_cases hi : k = i <;> by_cases hk : k = j <;>
        simp_all [StackProg.applyAct,act,fields,StackAct.apply,digits,List.replicate_succ]
    rw [e] at h
    have run := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp [fields,digits,List.replicate_succ]) h (ih (.one::t))
    rw [show 3*(n+1)+1 = 1+1+1+(3*n+1) by omega,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact run

theorem moveField_exec (i j : K) (hj : i ≠ j) (base : K → List Sym) (n : ℕ) (s t : List Sym) :
    (moveField i j).Exec (fields i j base (digits n s) t)
      (fields i j base s (digits n t)) (3*n+5) := by
  have a := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = j then StackAct.push .stop else .keep)
    (fields i j base (digits n s) t)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = j then .push .stop else .keep)
      (fields i j base (digits n s) t) = fields i j base (digits n s) (.stop::t) := by
    funext k
    by_cases hi : k = i <;> by_cases hk : k = j <;> simp_all [StackProg.applyAct,fields,StackAct.apply]
  rw [e] at a
  have b := moveDigits i j hj base n s (.stop::t)
  have c := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (fields i j base (.stop::s) (digits n t))
  have e' : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (fields i j base (.stop::s) (digits n t)) = fields i j base s (digits n t) := by
    funext k
    by_cases hi : k = i <;> simp_all [StackProg.applyAct,fields,StackAct.apply]
  rw [e'] at c
  have run := StackProg.Exec.seq a (StackProg.Exec.seq b c)
  rw [show 3*n+5 = 1+1+(3*n+1+1+1) by omega]
  exact run

end VHC.UnaryCompare


namespace VHC.EdgeScan
open CookPvsNP UnaryCompare MemberScan
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev work {X : Type} : Key X := .inl .work
private abbrev out {X : Type} : Key X := .inl .output
variable {X : Type} [DecidableEq X]

def testEdge : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (moveField inp work) (compareProg inp work out))

def edgeLoop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) testEdge

def edgeBit (e : ℕ × ℕ) : Sym := if e.1 = e.2 then .one else .stop

private theorem single (base : X → List Sym) (a b : ℕ) (s q r : List Sym) :
    ∃ k ≤ 6*a+3*b+20,
      testEdge.Exec (state base (.cons :: digits a (digits b s)) q [] r)
        (state base s q [] (edgeBit (a,b)::r)) k := by
  have pop := (stack_basic_macros inp (state base (.cons :: digits a (digits b s)) q [] r)).2.1
  have e : Function.update (state base (.cons :: digits a (digits b s)) q [] r) inp
      (digits a (digits b s)) = state base (digits a (digits b s)) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a (digits b s))) 1 at pop
  rw [e] at pop
  let u := state base s q [] r
  have eqs (l v : List Sym) : fields inp work u l v = state base l q v r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  have mv := moveField_exec (K := Key X) inp work (by simp [inp,work]) u a (digits b s) []
  simp only [eqs] at mv
  obtain ⟨k,hk,cmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work]) (by simp [inp,out])
    (by simp [work,out]) u b a s []
  have eqf : fields inp work (Function.update u out ((if b=a then Sym.one else .stop)::u out)) s [] =
      state base s q [] (edgeBit (a,b)::r) := by
    simp only [edgeBit,show (b = a) = (a = b) from propext eq_comm]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  rw [eqs,eqf] at cmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq mv cmp)⟩
  omega

def valSum (es : List (ℕ × ℕ)) := (es.map fun e => e.1 + e.2).sum

theorem edgeTests (base : X → List Sym) (es : List (ℕ × ℕ)) (s q r : List Sym) :
    ∃ k ≤ 23*es.length + 6*valSum es + 1,
      edgeLoop.Exec (state base (Code.code es ++ s) q [] r)
        (state base (.nil::s) q [] ((es.map edgeBit).reverse ++ r)) k := by
  induction es generalizing r with
  | nil => exact ⟨1,by simp [valSum],StackProg.Exec.loopFalse (by rfl)⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have pairCode : Code.code (a,b) = Code.code a ++ Code.code b := rfl
    have nc (n : ℕ) : Code.code n = List.replicate n Sym.one ++ [.stop] := rfl
    have ec : Code.code ((a,b)::es) ++ s = Sym.cons :: digits a (digits b (Code.code es ++ s)) := by
      change (((a,b)::es).flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc,pairCode,nc,digits,
        show Code.code es = es.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,
        List.singleton_append,List.nil_append]
    obtain ⟨j,hj,hb⟩ := single base a b (Code.code es ++ s) q r
    obtain ⟨k,hk,he⟩ := ih (edgeBit (a,b)::r)
    have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) hb he
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [valSum,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at *
      omega
    · rw [ec]
      simpa only [edgeLoop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using run

theorem loopless_iff (es : List (ℕ × ℕ)) : Loopless es ↔ Sym.one ∉ (es.map edgeBit).reverse := by
  simp [Loopless,edgeBit,List.mem_map]
  exact ⟨fun h x hx => h x x hx rfl,fun h a _ hab e => h a (e.symm ▸ hab)⟩

end VHC.EdgeScan


namespace VHC.GateTest
open CookPvsNP MemberScan CutField
abbrev K := MemberScan.Key Wire
private abbrev inp : K := .inl .input
private abbrev tmp : K := .inl .scratch
private abbrev bits : K := .inl .output
private abbrev result : K := .inl .work
private abbrev root : K := .inr .input

private def flagAct (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j = result then .push (if h (.inr .scratch) = some .one ∧ h bits ≠ some .one then .one else .stop)
  else .keep

def program : StackProg K Sym :=
  .seq (StackFrame.right splitGraph) <| .seq (probe .registered .preferred .scratch) <|
  .seq (copyProg (.inr .edges) inp tmp) <| .seq EdgeScan.edgeLoop <| .seq findMatch (.act flagAct)

def ok (V : List ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  (es.all fun e => decide (e.1 ≠ e.2)) && decide (p ∈ V)

theorem ok_iff (V : List ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : ok V es p ↔ Loopless es ∧ p ∈ V := by
  simp [ok,Loopless]

private theorem detect (r : List Sym) (legal : ∀ a ∈ r, a = .one ∨ a = .stop) :
    (r.dropWhile (· == Sym.stop)).head? = some .one ↔ Sym.one ∈ r := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have h := ih (fun b hb => legal b (List.mem_cons_of_mem _ hb))
    rcases legal a (by simp) with rfl | rfl <;> simp [h]

theorem run (V U : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) :
    let w := Code.code (V,U,es,k,p)
    ∃ t n, program.Exec (fun j => if j = root then w else []) t n ∧
      t result = [if ok V es p then .one else .stop] ∧
      n ≤ 6*w.length + MemberScan.probeCost V p + 6*(Code.code es).length +
        26*es.length + 6*EdgeScan.valSum es + 32 := by
  let base := splitStore V U es k p []
  let flag := if p ∈ V then Sym.one else .stop
  let b := Function.update base Wire.scratch [flag]
  let s := state b [] [] [] []
  have split := StackFrame.right_exec (fun _ : Reg => ([] : List Sym)) (splitGraph_exec V U es k p [])
  simp only [List.append_nil] at split
  have e₀ : (fun j : K => if j = root then Code.code (V,U,es,k,p) else []) =
      Sum.elim (fun _ : Reg => ([] : List Sym)) (fun j => if j = Wire.input then Code.code (V,U,es,k,p) else []) := by
    funext j; rcases j with j | j; · rfl
    cases j <;> rfl
  have e₁ : Sum.elim (fun _ : Reg => ([] : List Sym)) base = state base [] [] [] [] := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  rw [← e₀,show splitStore V U es k p [] = base from rfl,e₁] at split
  obtain ⟨n,hn,hp⟩ := probe_exec Wire.registered .preferred .scratch base V p rfl rfl
  have cp := stack_copy (.inr Wire.edges) inp tmp (by decide) (by decide) (by decide) s (by rfl)
  have ec : Function.update s inp (s (.inr Wire.edges) ++ s inp) = state b (Code.code es) [] [] [] := by
    funext j; rcases j with j | j
    · cases j <;> first | rfl | exact List.append_nil _
    · rfl
  rw [ec] at cp
  obtain ⟨m,hm,hed⟩ := EdgeScan.edgeTests b es [] [] []
  simp only [List.append_nil] at hed
  let r := (es.map EdgeScan.edgeBit).reverse
  obtain ⟨t,j,hj,hf,ht⟩ := find_exec b [.nil] [] r
  let final := state b [.nil] [] [] t
  have last := StackProg.Exec.act flagAct final
  have allBits : ∀ a ∈ r, a = .one ∨ a = .stop := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    by_cases h : e.1 = e.2 <;> simp [EdgeScan.edgeBit,h]
  have loopOK : t.head? ≠ some .one ↔ Loopless es := by
    rw [ht,EdgeScan.loopless_iff]
    exact not_congr (detect r allBits)
  have valid : (final (.inr .scratch)).head? = some .one ∧ (final bits).head? ≠ some .one ↔
      ok V es p := by
    change ([flag].head? = some .one ∧ t.head? ≠ some .one) ↔ _
    rw [loopOK,ok_iff]
    by_cases h : p ∈ V <;> simp [flag,h]
  have total := StackProg.Exec.seq split (.seq hp (.seq cp (.seq hed (.seq hf last))))
  refine ⟨_,_,total,?_,?_⟩
  · change (StackProg.applyAct flagAct final) result = _
    change [if (final (.inr .scratch)).head? = some .one ∧ (final bits).head? ≠ some .one then Sym.one else .stop] = _
    simp only [valid]
  · have he : (s (.inr .edges)).length = (Code.code es).length := rfl
    change n ≤ MemberScan.probeCost V p at hn
    simp only [r,List.length_reverse,List.length_map] at hj
    rw [he]
    omega

end VHC.GateTest


namespace VHC.Filter
open CookPvsNP
inductive Cell where
  | vertices | pool | stream | scratch | fst | snd | test | accum
  deriving DecidableEq
open Cell
private abbrev S := Cell → List Sym

def store (v u w a b ans r : List Sym) : S
  | .vertices => v | .pool => u | .stream => w | .scratch => []
  | .fst => a | .snd => b | .test => ans | .accum => r

private def readPair : StackProg Cell Sym :=
  .seq (popProg stream) (.seq (CutField.cut stream scratch fst .stop) (CutField.cut stream scratch snd .stop))

private theorem read_exec (v u s r : List Sym) (a b : ℕ) :
    let ca := Code.code a
    let cb := Code.code b
    readPair.Exec (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r)
      (store v u s ca cb [] r) (6*a+6*b+19) := by
  let ca := Code.code a
  let cb := Code.code b
  let t := store v u (ca ++ (cb ++ s)) [] [] [] r
  let t' := store v u (cb ++ s) ca [] [] r
  have pop := (stack_basic_macros stream (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r)).2.1
  have ep : Function.update (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r) stream
      (ca ++ (cb ++ s)) = t := by funext j; cases j <;> rfl
  change (popProg stream).Exec _ (Function.update _ stream (ca ++ (cb ++ s))) 1 at pop
  rw [ep] at pop
  have readA := CutField.cut_at stream scratch fst (by decide) (by decide) (by decide) t .stop
    (List.replicate a .one) (by simp) (cb ++ s) (by simp [t,store,ca,Code.code,List.append_assoc]) (by rfl)
  have readB := CutField.cut_at stream scratch snd (by decide) (by decide) (by decide) t' .stop
    (List.replicate b .one) (by simp) s (by simp [t',store,cb,Code.code,List.append_assoc]) (by rfl)
  have ea : Function.update (Function.update t stream (cb ++ s)) fst
      (List.replicate a .one ++ .stop :: t fst) = t' := by funext j; cases j <;> rfl
  have eb : Function.update (Function.update t' stream s) snd
      (List.replicate b .one ++ .stop :: t' snd) = store v u s ca cb [] r := by
    funext j; cases j <;> rfl
  rw [ea] at readA
  rw [eb] at readB
  simp only [List.length_replicate] at readA readB
  have run := StackProg.Exec.seq pop (.seq readA readB)
  rw [show 6*a+6*b+19 = 1+1+(6*a+8+1+(6*b+8)) by omega]
  exact run

private def drain (c : Cell) (keep : Bool) : StackProg Cell Sym :=
  transferProg c (fun j => keep && decide (j = accum))

private def finish (keep : Bool) : StackProg Cell Sym :=
  .seq (.act (fun _ j => if keep && decide (j = accum) then .push .cons else .keep))
    (.seq (drain fst keep) (drain snd keep))

private theorem finish_exec (v u s a b r : List Sym) (keep : Bool) :
    (finish keep).Exec (store v u s a b [] r)
      (store v u s [] [] [] (if keep then (.cons :: a ++ b).reverse ++ r else r))
      (3*a.length+3*b.length+5) := by
  let t := store v u s a b [] (if keep then Sym.cons :: r else r)
  let t' := store v u s [] b [] (if keep then a.reverse ++ .cons :: r else r)
  have mark : (StackProg.act fun (_ : Cell → Option Sym) j =>
      if keep && decide (j = accum) then .push .cons else .keep).Exec (store v u s a b [] r) t 1 := by
    convert StackProg.Exec.act _ (store v u s a b [] r) using 1
    funext j; cases j <;> cases keep <;> rfl
  have da := stack_transfer fst (fun j => keep && decide (j = accum)) t
  have db := stack_transfer snd (fun j => keep && decide (j = accum)) t'
  have ea : transferStore fst (fun j => keep && decide (j = accum)) t = t' := by
    funext j; cases j <;> cases keep <;> rfl
  have eb : transferStore snd (fun j => keep && decide (j = accum)) t' =
      store v u s [] [] [] (if keep then (.cons :: a ++ b).reverse ++ r else r) := by
    funext j; cases j <;> cases keep <;> first | rfl | simp [t',store,transferStore,List.append_assoc]
  rw [ea] at da
  rw [eb] at db
  have run := StackProg.Exec.seq mark (.seq da db)
  change (finish keep).Exec _ _ (3*a.length+3*b.length+5)
  rw [show 3*a.length+3*b.length+5 = 1+1+(3*a.length+1+1+(3*b.length+1)) by omega]
  exact run



private def full (s : S) : MemberScan.Key Cell → List Sym :=
  Sum.elim (fun _ => []) s

private theorem lift_exec {p : StackProg Cell Sym} {s t : S} {n}
    (h : p.Exec s t n) : (StackFrame.right p).Exec (full s) (full t) n :=
  StackFrame.right_exec _ h

private def decidePair := MemberScan.allowed vertices pool fst snd test

private def step : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right readPair) <| .seq decidePair <|
  .branch (fun h => decide (h (.inr test) = some .one))
    (StackFrame.right (.seq (popProg test) (finish true)))
    (StackFrame.right (.seq (popProg test) (finish false)))

def selected (V U : List ℕ) (e : ℕ × ℕ) :=
  decide (e.1 ∈ V ++ U ∧ e.2 ∈ V ++ U)

private def cost (V U : List ℕ) (e : ℕ × ℕ) :=
  MemberScan.probeCost V e.1 + MemberScan.probeCost U e.1 +
    MemberScan.probeCost V e.2 + MemberScan.probeCost U e.2 + 9*(e.1+e.2)+64

private theorem step_exec (V U : List ℕ) (a b : ℕ) (s r : List Sym) :
    let v := Code.code V
    let u := Code.code U
    let w := Sym.cons :: Code.code (a,b)
    ∃ k ≤ cost V U (a,b), step.Exec
      (full (store v u (w ++ s) [] [] [] r))
      (full (store v u s [] [] [] (if selected V U (a,b) then w.reverse ++ r else r))) k := by
  let v := Code.code V
  let u := Code.code U
  let ca := Code.code a
  let cb := Code.code b
  let base := store v u s ca cb [] r
  let ok := selected V U (a,b)
  let marked := Function.update base test [if ok then Sym.one else .stop]
  have start := lift_exec (read_exec v u s r a b)
  have hpred := MemberScan.allowed_pushes vertices pool fst snd test base V U a b
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) []
  obtain ⟨k,hk,hpred⟩ := hpred
  have h : decidePair.Exec (full base) (full marked) k := by
    unfold decidePair
    convert hpred using 1 <;> funext j <;> rcases j with j | j
    all_goals cases j <;> rfl
  have pop := (stack_basic_macros test marked).2.1
  have ep : Function.update marked test (marked test).tail = base := by funext j; cases j <;> rfl
  rw [ep] at pop
  have tailRun := lift_exec (StackProg.Exec.seq pop (finish_exec v u s ca cb r ok))
  have branchRun : (StackProg.branch (fun h : MemberScan.Key Cell → Option Sym => decide (h (.inr test) = some .one))
      (StackFrame.right (.seq (popProg test) (finish true)))
      (StackFrame.right (.seq (popProg test) (finish false)))).Exec (full marked)
        (full (store v u s [] [] [] (if ok then (.cons :: ca ++ cb).reverse ++ r else r)))
        (1+(1+1+(3*ca.length+3*cb.length+5))) := by
    cases e : ok
    · apply StackProg.Exec.branchFalse (by simp [full,marked,e])
      simpa [e] using tailRun
    · apply StackProg.Exec.branchTrue (by simp [full,marked,e])
      simpa [e] using tailRun
  have run := StackProg.Exec.seq start (.seq h branchRun)
  have caL : ca.length = a+1 := by simp [ca,Code.code]
  have cbL : cb.length = b+1 := by simp [cb,Code.code]
  refine ⟨6*a+6*b+19+1+(k+1+(1+(1+1+(3*ca.length+3*cb.length+5)))),?_,?_⟩
  · change 6*a+6*b+19+1+(k+1+(1+(1+1+(3*ca.length+3*cb.length+5)))) ≤ _
    simp only [cost]
    omega
  · simpa only [step,ca,cb,show Code.code (a,b) = Code.code a ++ Code.code b from rfl,
      List.cons_append,List.append_assoc] using run


def scan : StackProg (MemberScan.Key Cell) Sym :=
  .loop (fun h => decide (h (.inr stream) = some .cons)) step

def payload (es : List (ℕ × ℕ)) := es.flatMap (fun e => Sym.cons :: Code.code e)

def scanCost (V U : List ℕ) (es : List (ℕ × ℕ)) :=
  (es.map (fun e => cost V U e + 2)).sum + 1

/-- Stable filtering of an edge stream. The output bank stores the retained
payload in reverse order, ready for one final transfer. -/
theorem scan_exec (V U : List ℕ) (es : List (ℕ × ℕ)) (s r : List Sym) :
    ∃ k ≤ scanCost V U es, scan.Exec
      (full (store (Code.code V) (Code.code U) (Code.code es ++ s) [] [] [] r))
      (full (store (Code.code V) (Code.code U) (.nil::s) [] [] []
        ((payload (es.filter (selected V U))).reverse ++ r))) k := by
  induction es generalizing r with
  | nil => exact ⟨1,by simp [scanCost],StackProg.Exec.loopFalse (by rfl)⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    let w := Sym.cons :: Code.code (a,b)
    let acc := if selected V U (a,b) then w.reverse ++ r else r
    obtain ⟨i,hi,body⟩ := step_exec V U a b (Code.code es ++ s) r
    obtain ⟨j,hj,rest⟩ := ih acc
    have run := StackProg.Exec.loopTrue (test := fun h : MemberScan.Key Cell → Option Sym =>
        decide (h (.inr stream) = some .cons)) (by rfl) body rest
    have word : Code.code ((a,b)::es) ++ s = w ++ (Code.code es ++ s) := by
      change (payload ((a,b)::es) ++ [.nil]) ++ s = _ ++ ((payload es ++ [.nil]) ++ s)
      simp [payload,w,List.append_assoc]
    refine ⟨1+i+1+j,?_,?_⟩
    · change 1+i+1+j ≤ _
      simp only [scanCost,List.map_cons,List.sum_cons] at *
      omega
    · rw [word]
      cases h : selected V U (a,b) <;>
        simpa [scan,acc,h,payload,w,List.filter_cons,List.append_assoc] using run

private def size {α : Type} [Code α] (x : α) := (Code.code x).length
@[simp] private theorem num_size (x : ℕ) : size x = x + 1 := by
  change (List.replicate x Sym.one ++ [Sym.stop]).length = _; simp
@[simp] private theorem pair_size {α β : Type} [Code α] [Code β] (a : α) (b : β) :
    size (a,b) = size a + size b := List.length_append
@[simp] private theorem nil_size {α : Type} [Code α] : size ([] : List α) = 1 := rfl
@[simp] private theorem cons_size {α : Type} [Code α] (x : α) (xs : List α) :
    size (x::xs) = size x + size xs + 1 := by
  change (((x::xs).flatMap (fun a => Sym.cons :: Code.code a)) ++ [Sym.nil]).length =
    (Code.code x).length + ((xs.flatMap (fun a => Sym.cons :: Code.code a)) ++ [Sym.nil]).length + 1
  simp


private theorem probe_bound (xs : List ℕ) (n : ℕ) :
    MemberScan.probeCost xs n ≤ 100*(n+1)*(size xs+1) := by
  have h : xs.length ≤ size xs ∧ xs.sum ≤ size xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp <;> omega
  have mul := Nat.mul_le_mul_left (9*n+40) h.1
  change (9*n+40)*xs.length+3*xs.sum+6*size xs+9*n+32 ≤ _
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem scanCost_bound (V U : List ℕ) (es : List (ℕ × ℕ)) :
    scanCost V U es ≤ 400*(size V + size U + 1)*size es := by
  induction es with
  | nil => simp [scanCost,Nat.mul_add]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have h₁ := probe_bound V a
    have h₂ := probe_bound U a
    have h₃ := probe_bound V b
    have h₄ := probe_bound U b
    have hstep : scanCost V U ((a,b)::es) = cost V U (a,b)+2+scanCost V U es := by
      simp [scanCost,Nat.add_assoc]
    rw [hstep]
    simp only [cons_size,pair_size,num_size,cost]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    simp only [Nat.mul_comm a (size V),Nat.mul_comm a (size U),
      Nat.mul_comm b (size V),Nat.mul_comm b (size U)] at *
    omega


instance : Fintype Cell where
  elems := {vertices,pool,stream,scratch,fst,snd,test,accum}
  complete := by intro j; cases j <;> simp

private def front (xs : List ℕ) := xs.flatMap (fun x => Sym.cons :: Code.code x)

private def load (dst : Cell) := CutField.cut stream scratch dst .nil

private theorem load_exec (dst : Cell) (hv : stream ≠ dst) (hs : scratch ≠ dst) (xs : List ℕ)
    (s : List Sym) (st : S) (hin : st stream = Code.code xs ++ s) (hempty : st scratch = []) :
    (load dst).Exec st (Function.update (Function.update st stream s) dst (Code.code xs ++ st dst))
      (6*(front xs).length+8) := by
  have hd : Sym.nil ∉ front xs := by
    have hn (x : ℕ) : Sym.nil ∉ Code.code x := by change Sym.nil ∉ List.replicate x .one ++ [.stop]; simp
    simp [front,hn]
  have hx : Code.code xs = front xs ++ [.nil] := rfl
  have run := CutField.cut_at stream scratch dst (by decide) hv hs st .nil (front xs) hd s
    (by simpa [hx,List.append_assoc] using hin) hempty
  simpa [load,hx,List.append_assoc] using run

private def emit : StackProg Cell Sym :=
  .seq (pushProg scratch .nil) (transferProg accum (fun j => decide (j = scratch)))

def streamFilter : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right (load vertices)) <| .seq (StackFrame.right (load pool)) <|
    .seq scan (StackFrame.right emit)

theorem payload_bound (es : List (ℕ × ℕ)) (g : ℕ × ℕ → Bool) :
    (payload (es.filter g)).length ≤ size es := by
  induction es with
  | nil => simp [payload]
  | cons e es ih =>
    rw [cons_size]
    have he : (Code.code e).length = size e := rfl
    cases h : g e <;> simp [payload,List.filter_cons,h] at ih ⊢ <;> omega

theorem filter_run (V U : List ℕ) (es : List (ℕ × ℕ)) (tailWord : List Sym) :
    ∃ t n, streamFilter.Exec (fun j => if j = .inr stream then
      Code.code V ++ (Code.code U ++ (Code.code es ++ tailWord)) else []) t n ∧
      t (.inr scratch) = Code.code (es.filter (selected V U)) ∧
      n ≤ 450*((Code.code (V,U,es)).length+1)^2 := by
    let v := Code.code V
    let u := Code.code U
    let w := Code.code es ++ tailWord
    let z := payload (es.filter (selected V U))
    let s₀ := store [] [] (v ++ (u ++ w)) [] [] [] []
    let s₁ := store v [] (u ++ w) [] [] [] []
    let s₂ := store v u w [] [] [] []
    let s₃ := store v u (.nil :: tailWord) [] [] [] z.reverse
    have l₁ := load_exec vertices (by decide) (by decide) V (u ++ w) s₀ rfl rfl
    have l₂ := load_exec pool (by decide) (by decide) U w s₁ rfl rfl
    have eq₁ : Function.update (Function.update s₀ stream (u ++ w)) vertices
        (Code.code V ++ s₀ vertices) = s₁ := by funext j; cases j <;> first | rfl | exact List.append_nil _
    have eq₂ : Function.update (Function.update s₁ stream w) pool (Code.code U ++ s₁ pool) = s₂ := by
      funext j; cases j <;> first | rfl | exact List.append_nil _
    rw [eq₁] at l₁
    rw [eq₂] at l₂
    obtain ⟨n,hbound,hr⟩ := scan_exec V U es tailWord []
    simp only [List.append_nil] at hr
    have p := (stack_basic_macros scratch s₃).1 Sym.nil
    let s₄ := Function.update s₃ scratch [.nil]
    have tr := stack_transfer accum (fun j => decide (j = scratch)) s₄
    have run := StackProg.Exec.seq (lift_exec l₁) (.seq (lift_exec l₂) (.seq hr (lift_exec (.seq p tr))))
    have init : (fun j : MemberScan.Key Cell => if j = .inr stream then Code.code V ++ (Code.code U ++ (Code.code es ++ tailWord)) else []) = full s₀ := by
      funext j; rcases j with j | j; · cases j <;> rfl
      cases j <;> rfl
    rw [init]
    refine ⟨_,_,run,?_,?_⟩
    · change (transferStore accum (fun j => decide (j = scratch)) s₄) scratch = _
      simp [s₄,s₃,store,transferStore,z,show Code.code (es.filter (selected V U)) =
        payload (es.filter (selected V U)) ++ [.nil] from rfl]
    · have he := scanCost_bound V U es
      have hz := payload_bound es (selected V U)
      have la : (front V).length+1 = size V := by change _ = (front V ++ [Sym.nil]).length; simp
      have lb : (front U).length+1 = size U := by change _ = (front U ++ [Sym.nil]).length; simp
      have lr : (s₄ accum).length = z.length := by simp [s₄,s₃,store]
      rw [lr]
      change _ ≤ 450*(size (V,U,es)+1)^2
      simp only [pair_size,pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
      change z.length ≤ size es at hz
      omega

theorem filter_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ (V U : List ℕ) (es : List (ℕ × ℕ)), f (Code.code (V,U,es)) =
        Code.code (es.filter (selected V U))) ∧
      ∀ w, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ), w = Code.code x) → f w = [] := by
  let out := fun (x : List ℕ × List ℕ × List (ℕ × ℕ)) =>
    Code.code (x.2.2.filter (selected x.1 x.2.1))
  obtain ⟨g,hp,hy,hn⟩ := StackGuard.compile_codes (Sum.inr stream : MemberScan.Key Cell)
    (.inr scratch) (by decide) streamFilter out 450 2 (by
    rintro ⟨V,U,es⟩
    simpa [out,Code.code] using filter_run V U es [])
  exact ⟨g,hp,fun V U es => hy (V,U,es),hn⟩

end VHC.Filter


namespace VHC.YoungControl.GateStack
open CookPvsNP
variable {K : Type} [DecidableEq K]
def store (i o : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = o then t else base k

def tallyAct (i o : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = o ∧ h i = some .one then .push .one else .keep

def tallyLoop (i o : K) : StackProg K Sym :=
  .loop (fun h => (h i).isSome && decide (h i ≠ some .nil)) (.act (tallyAct i o))

def tallyList (i o : K) : StackProg K Sym :=
  .seq (tallyLoop i o) (.act (fun _ k => if k = i then .pop else .keep))

private theorem tallyBody (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (a : Sym) (s t : List Sym) :
    StackProg.applyAct (tallyAct i o) (store i o base (a::s) t) =
      store i o base s (if a = .one then .one::t else t) := by
  funext k
  by_cases hi : k = i
  · subst k; simp [StackProg.applyAct,tallyAct,store,StackAct.apply]
  · by_cases ho : k = o <;> cases a <;>
      simp [StackProg.applyAct,tallyAct,store,StackAct.apply,hi,ho,Ne.symm hne]

private theorem tallySegment (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (end_ t : List Sym) (he : end_.head? = none ∨ end_.head? = some .nil) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ end_) t)
      (store i o base end_ (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa [store,tallyLoop] using
      (StackProg.Exec.loopFalse (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
        (p := .act (tallyAct i o)) (s := store i o base end_ t) (by rcases he with h | h <;> simp [store,h]))
  | cons a w ih =>
    have ha : a ≠ .nil := by intro h; subst a; simp at hw
    have hw' : Sym.nil ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have h1 := StackProg.Exec.act (tallyAct i o) (store i o base (a :: (w ++ end_)) t)
    rw [tallyBody i o hne] at h1
    have h2 := ih hw' (if a = .one then .one::t else t)
    have run := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
      (by simp [store,ha]) h1 h2
    cases a <;> simp_all [tallyLoop,List.count_cons,List.replicate_succ',
      List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem tallyPrefix (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (s t : List Sym) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ .nil :: s) t)
      (store i o base (.nil :: s) (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := tallySegment i o hne base w hw (.nil::s) t (Or.inr rfl)

def payload (xs : List ℕ) : List Sym :=
  xs.flatMap fun x => Sym.cons :: (List.replicate x .one ++ [.stop])

private theorem payload_no_nil (xs : List ℕ) : Sym.nil ∉ payload xs := by
  simp [payload]

theorem payload_count (xs : List ℕ) : (payload xs).count .one = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [payload,List.count_cons] using congrArg (x + ·) ih

/-- Consume one encoded vertex list, push one unary digit per unit of its sum,
and preserve the input suffix and all other stacks. -/
theorem tallyList_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (xs : List ℕ) (s t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base (Code.code xs ++ s) t)
      (store i o base s (List.replicate xs.sum .one ++ t)) (3*(payload xs).length+3) := by
  have h := tallyPrefix i o hne base (payload xs) (payload_no_nil xs) s t
  rw [payload_count] at h
  let tmp := List.replicate xs.sum Sym.one ++ t
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (.nil :: s) tmp) = store i o base s tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply]
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (.nil :: s) tmp)
  rw [e] at h2
  have result := StackProg.Exec.seq h h2
  change StackProg.Exec _ ((store i o base ((payload xs ++ [.nil]) ++ s) t)) _ _
  simpa [List.append_assoc,tmp,tallyList,Nat.add_assoc] using result

def freshProg (i o : K) : StackProg K Sym :=
  .seq (tallyList i o) (.seq (tallyList i o)
    (.act (fun _ k => if k = o then .push .one else .keep)))

/-- The reduction's fresh vertex is the unary sum over both lists plus one. -/
theorem fresh_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (V U : List ℕ) (s t : List Sym) :
    StackProg.Exec (freshProg i o)
      (store i o base (Code.code V ++ (Code.code U ++ s)) t)
      (store i o base s (List.replicate (gateVertex V U) .one ++ t))
      ((3*(payload V).length+3)+1+((3*(payload U).length+3)+1+1)) := by
  let tmp := List.replicate U.sum Sym.one ++ (List.replicate V.sum Sym.one ++ t)
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = o then StackAct.push .one else .keep)
    (store i o base s tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = o then .push .one else .keep)
      (store i o base s tmp) = store i o base s (.one :: tmp) := by
    funext k
    by_cases ho : k = o
    · subst k; simp [StackProg.applyAct,store,StackAct.apply,Ne.symm hne]
    · by_cases hi : k = i <;> simp [StackProg.applyAct,store,StackAct.apply,hi,ho,hne]
  rw [e] at h
  have r := StackProg.Exec.seq (tallyList_exec i o hne base V (Code.code U ++ s) t)
    (StackProg.Exec.seq (tallyList_exec i o hne base U s (List.replicate V.sum .one ++ t)) h)
  have hv : List.replicate (gateVertex V U) Sym.one ++ t = .one :: tmp := by
    unfold gateVertex
    rw [List.sum_append, List.replicate_succ, Nat.add_comm V.sum U.sum,
      List.replicate_add, List.cons_append, List.append_assoc]
  rw [hv]
  exact r

def fieldPrefix (w : List Sym) := w.takeWhile (· != Sym.nil)
def remaining (w : List Sym) := w.dropWhile (· != Sym.nil)
def afterField (w : List Sym) := (remaining w).tail
def weight (w : List Sym) := (fieldPrefix w).count .one

private theorem splitWord (w : List Sym) : fieldPrefix w ++ remaining w = w :=
  List.takeWhile_append_dropWhile ..

private theorem prefix_no_nil (w : List Sym) : Sym.nil ∉ fieldPrefix w := by
  induction w with
  | nil => simp [fieldPrefix]
  | cons a w ih => cases a <;> simp_all [fieldPrefix]

private theorem delimiter (w : List Sym) :
    (remaining w).head? = none ∨ (remaining w).head? = some Sym.nil := by
  induction w with
  | nil => simp [remaining]
  | cons a w ih => cases a <;> simp_all [remaining]

theorem tallyAny (i o : K) (hne : i ≠ o) (base : K → List Sym) (w t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base w t)
      (store i o base (afterField w) (List.replicate (weight w) .one ++ t))
      (3*(fieldPrefix w).length+3) := by
  have h := tallySegment i o hne base (fieldPrefix w) (prefix_no_nil w) (remaining w) t (delimiter w)
  rw [splitWord] at h
  let tmp := List.replicate (weight w) Sym.one ++ t
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (remaining w) tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (remaining w) tmp) = store i o base (afterField w) tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply,afterField]
  rw [e] at h2
  exact StackProg.Exec.seq h h2

theorem field_sizes (w : List Sym) :
    (fieldPrefix w).length + (fieldPrefix (afterField w)).length ≤ w.length := by
  have e := congrArg List.length (splitWord w)
  have f := congrArg List.length (splitWord (afterField w))
  simp only [List.length_append] at e f
  have h : (afterField w).length ≤ (remaining w).length := by simp [afterField]
  omega

end VHC.YoungControl.GateStack


namespace VHC.GateSources
open CookPvsNP GateCalc CutField YoungControl

private def sz {T : Type} [Code T] (x : T) := (Code.code x).length

@[simp] private theorem pair_sz {A B : Type} [Code A] [Code B] (a : A) (b : B) :
    sz (a,b) = sz a + sz b := List.length_append
@[simp] private theorem nat_sz (a : ℕ) : sz a = a+1 := by simp [sz,Code.code]

private theorem cons_sz {A : Type} [Code A] (a : A) (xs : List A) :
    sz (a::xs) = sz a + sz xs + 1 := by
  change (((a::xs).flatMap (fun x => Sym.cons :: Code.code x)) ++ [Sym.nil]).length =
    (Code.code a).length + ((xs.flatMap (fun x => Sym.cons :: Code.code x)) ++ [Sym.nil]).length + 1
  simp
private theorem counts (V : List ℕ) : V.length ≤ sz V ∧ V.sum ≤ sz V := by
  induction V with
  | nil => simp [sz,Code.code]
  | cons a l ih => simp [cons_sz] <;> omega
private theorem edgeCounts (es : List (ℕ × ℕ)) : es.length ≤ sz es ∧ EdgeScan.valSum es ≤ sz es := by
  induction es with
  | nil => simp [sz,Code.code,EdgeScan.valSum]
  | cons e l ih => obtain ⟨a,b⟩ := e; simp [cons_sz,EdgeScan.valSum] at * <;> omega
private theorem big (n : ℕ) : n+1 ≤ (n+1)^2 := by
  simpa using Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 2)

def field (o : Wire) (x : MemberAddInput) :=
  let (v,u,es,k,p) := x
  splitStore v u es k p [] o

def projection (o : Wire) : Source (field o) where
  K := Wire
  input := .input
  output := o
  prog := splitGraph
  coeff := 24
  runs := by
    rintro ⟨v,u,es,k,p⟩
    have hr := splitGraph_exec v u es k p []
    simp only [List.append_nil] at hr
    refine ⟨_,_,hr,rfl,?_⟩
    have h : (field o (v,u,es,k,p)).length ≤ sz (v,u,es,k,p) := by
      cases o <;> simp [field,splitStore,sz,Code.code,List.length_append] <;> omega
    have hh := big (sz (v,u,es,k,p))
    change 6*sz (v,u,es,k,p)+16+_ ≤ 24*(sz (v,u,es,k,p)+1)^2
    omega

def freshWord (x : MemberAddInput) := Code.code (gateVertex x.1 x.2.1)

def fresh : Source freshWord where
  K := Bool
  input := false
  output := true
  prog := .seq (pushProg true .stop) (GateStack.freshProg false true)
  coeff := 24
  runs := by
    rintro ⟨V,U,es,k,p⟩
    let w := Code.code (V,U,es,k,p)
    have push := (stack_basic_macros true (initial false w)).1 Sym.stop
    have run := GateStack.fresh_exec false true (by decide) (fun _ => []) V U (Code.code (es,k,p)) [.stop]
    have eqs : Function.update (initial false w) true (.stop :: initial false w true) =
        GateStack.store false true (fun _ => []) (Code.code V ++ (Code.code U ++ Code.code (es,k,p))) [.stop] := by
      funext j; cases j <;> rfl
    rw [eqs] at push
    refine ⟨_,_,StackProg.Exec.seq push run,rfl,?_⟩
    have hl (v : List ℕ) : (GateStack.payload v).length+1 = sz v := by
      change _ = (GateStack.payload v ++ [Sym.nil]).length
      simp
    have hv := hl V
    have hu := hl U
    have cv := (counts V).2
    have cu := (counts U).2
    have L := big (sz (V,U,es,k,p))
    change _ + sz (gateVertex V U) ≤ 24*(sz (V,U,es,k,p)+1)^2
    simp only [nat_sz,gateVertex,List.sum_append,pair_sz] at *
    omega

def filterWord (x : MemberAddInput) := Code.code (x.2.2.1.filter (Filter.selected x.1 x.2.1))

def filtered : Source filterWord where
  K := MemberScan.Key Filter.Cell
  input := .inr .stream
  output := .inr .scratch
  prog := Filter.streamFilter
  coeff := 451
  runs := by
    rintro ⟨V,U,es,k,p⟩
    obtain ⟨t,n,hr,ho,ht⟩ := Filter.filter_run V U es (Code.code (k,p))
    have hc : Code.code (V,U,es,k,p) =
      Code.code V ++ (Code.code U ++ (Code.code es ++ Code.code (k,p))) := rfl
    refine ⟨t,n,hr,ho,?_⟩
    have hz := Filter.payload_bound es (Filter.selected V U)
    change (Filter.payload _).length ≤ sz es at hz
    have outsz : (filterWord (V,U,es,k,p)).length = (Filter.payload (es.filter (Filter.selected V U))).length+1 := by
      change (Filter.payload _ ++ [Sym.nil]).length = _; simp
    have h₁ : sz (V,U,es)+1 ≤ sz (V,U,es,k,p)+1 := by simp <;> omega
    have hh := Nat.pow_le_pow_left h₁ 2
    have L := big (sz (V,U,es,k,p))
    have h₂ : sz es ≤ sz (V,U,es,k,p) := by simp <;> omega
    change n ≤ 450*(sz (V,U,es)+1)^2 at ht
    change n+_ ≤ 451*(sz (V,U,es,k,p)+1)^2
    omega

def flagWord (x : MemberAddInput) := [if GateTest.ok x.1 x.2.2.1 x.2.2.2.2 then Sym.one else .stop]

def validity : Source flagWord where
  K := GateTest.K
  input := .inr .input
  output := .inl .work
  prog := GateTest.program
  coeff := 220
  runs := by
    rintro ⟨V,U,es,k,p⟩
    obtain ⟨t,n,hr,ho,ht⟩ := GateTest.run V U es k p
    refine ⟨t,n,hr,ho,?_⟩
    let N := sz (V,U,es,k,p)
    have length_eq : N = sz V + (sz U + (sz es + ((k+1)+(p+1)))) := by
      simp only [N,pair_sz,nat_sz]
    have numer : p ≤ N := by omega
    have vs : sz V ≤ N := by omega
    have ed : sz es ≤ N := by omega
    obtain ⟨vl,vsum⟩ := counts V
    obtain ⟨el,esum⟩ := edgeCounts es
    have hmul := Nat.mul_le_mul numer (le_trans vl vs)
    have hmono := big N
    change n ≤ 6*N + ((9*p+40)*V.length+3*V.sum+6*sz V+9*p+32) +
      6*sz es + 26*es.length + 6*EdgeScan.valSum es + 32 at ht
    change n+1 ≤ 220*(N+1)^2
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega

end VHC.GateSources


namespace VHC.YoungControl.AddEncodingBridge
open CookPvsNP EncodedPair

def raw (x : MemberAddInput) : GraphAddElection :=
  graphElection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem valid : Computes GateSources.flagWord := by
  let p := GateSources.validity
  apply StackGuard.compile_codes p.input p.output (by decide) p.prog _ p.coeff 2
  intro x
  obtain ⟨t,n,hr,ho,ht⟩ := p.runs x
  exact ⟨t,n,hr,ho,by omega⟩

/-- A Cook transducer for the raw graph election suffices for the guarded,
deduplicated map on all words, including malformed input. -/
theorem reduce (h : Computes (fun x => Code.code (raw x))) :
    Computes (fun x => Code.code (graphAddElection x)) := by
  have body := chain (F := NormalizeGraph.normalize) NormalizeGraph.polytime h
    (by rintro ⟨V,U,E,k,v⟩; simp [Code.code])
  let ok := fun x : MemberAddInput => GateTest.ok x.1 x.2.2.1 x.2.2.2.2
  have check : Computes (fun x => [if ok x then Sym.one else .stop]) := valid
  have result := guard (Code.code (([],[],[],0,0) : GraphAddElection)) check body
  convert result using 2
  rename_i x
  rcases x with ⟨V,U,E,k,v⟩
  change Code.code (if (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V then _ else _) =
    (if GateTest.ok V E v then _ else _)
  by_cases good : Loopless E ∧ v ∈ V
  · have b := (GateTest.ok_iff V E v).2 good
    simp only [Loopless] at good
    rw [if_pos good,if_pos b] <;> rfl
  · have b := mt (GateTest.ok_iff V E v).1 good
    simp only [Loopless] at good
    rw [if_neg good,if_neg b]

end VHC.YoungControl.AddEncodingBridge


namespace VHC.YoungControl.CandidateRange
open CookPvsNP

/-- The physical candidate identifiers form one uninterrupted interval. -/
theorem candidate_ids (N m : ℕ) :
    (List.range (2+m)).flatMap (cloneBlock N 0) = List.range (2 + m*N) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.add_succ,List.range_succ,List.flatMap_append,ih]
    rw [Nat.succ_mul,← Nat.add_assoc,List.range_add (n := 2+m*N) (m := N)]
    simp [cloneBlock,show ¬ (2+m<2) by omega]

inductive Cell where | countdown | scratch | output
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {countdown,scratch,output}
  complete := by intro j; cases j <;> simp

private def st (n : ℕ) (out : List Sym) : Cell → List Sym
  | .countdown => Code.code n | .scratch => [] | .output => out

private def body : StackProg Cell Sym := .seq (popProg countdown)
  (.seq (copyProg countdown output scratch) (pushProg output .cons))

private theorem body_run (n : ℕ) (out : List Sym) :
    body.Exec (st (n+1) out) (st n (Sym.cons :: (Code.code n ++ out))) (6*n+13) := by
  have pop := (stack_basic_macros countdown (st (n+1) out)).2.1
  have e : Function.update (st (n+1) out) countdown ((st (n+1) out countdown).tail) = st n out := by
    funext j; cases j <;> simp [st,Code.code,List.replicate_succ]
  rw [e] at pop
  have cp := stack_copy countdown output scratch (by decide) (by decide) (by decide) (st n out) rfl
  have ec : Function.update (st n out) output ((st n out countdown) ++ st n out output) =
      st n (Code.code n ++ out) := by funext j; cases j <;> rfl
  rw [ec] at cp
  have push := (stack_basic_macros output (st n (Code.code n ++ out))).1 Sym.cons
  have ep : Function.update (st n (Code.code n ++ out)) output (.cons :: (Code.code n ++ out)) =
      st n (.cons :: (Code.code n ++ out)) := by funext j; cases j <;> rfl
  change (pushProg output Sym.cons).Exec _ (Function.update _ output (.cons :: (Code.code n ++ out))) 1 at push
  rw [ep] at push
  have len : (st n out countdown).length = n+1 := by simp [st,Code.code]
  rw [len] at cp
  rw [show 6*n+13 = 1+1+(6*(n+1)+3+1+1) by omega]
  exact .seq pop (.seq cp push)

private def payload (xs : List ℕ) := xs.flatMap (fun i => Sym.cons :: Code.code i)
private def test (h : Cell → Option Sym) := decide (h countdown = some .one)
private def clock : ℕ → ℕ
  | 0 => 1
  | n+1 => 1+(6*n+13)+1+clock n

private theorem loop_run (n : ℕ) (out : List Sym) :
    (StackProg.loop test body).Exec (st n out) (st 0 (payload (List.range n) ++ out)) (clock n) := by
  induction n generalizing out with
  | zero => exact .loopFalse (by rfl)
  | succ n ih =>
    have r := StackProg.Exec.loopTrue (test := test)
      (show test (fun k => (st (n+1) out k).head?) = true by simp [test,st,Code.code,List.replicate_succ])
      (body_run n out) (ih (Sym.cons :: (Code.code n ++ out)))
    simpa [clock,List.range_succ,payload,List.append_assoc] using r

private theorem clock_bound (n : ℕ) : clock n ≤ 15*(n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 1+(6*n+13)+1+clock n ≤ 15*(n+1+1)^2
    simp only [pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ n : ℕ, f (Code.code n) = Code.code (List.range n)) ∧
    ∀ w, (¬ ∃ n : ℕ, w = Code.code n) → f w = [] := by
  apply StackGuard.compile_codes countdown output (by decide)
    (.seq (pushProg output .nil) (.loop test body)) _ 17 2
  intro n
  let init := fun j : Cell => if j=countdown then Code.code n else []
  have start := (stack_basic_macros output init).1 Sym.nil
  have e : Function.update init output (.nil :: init output) = st n [.nil] := by
    funext j; cases j <;> rfl
  rw [e] at start
  have r := StackProg.Exec.seq start (loop_run n [.nil])
  refine ⟨_,_,r,rfl,?_⟩
  have h := clock_bound n
  have len : (Code.code n).length = n+1 := by simp [Code.code]
  rw [len]; simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at * <;> omega

end VHC.YoungControl.CandidateRange


namespace VHC.YoungControl.CloneCount
open CookPvsNP

inductive Cell where | input | tmp | repetitions | stride | output
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {input,tmp,repetitions,stride,output}
  complete := by intro j; cases j <;> simp

private def digits (m : ℕ) := List.replicate m Sym.one

private def reg (i a b o : List Sym) : Cell → List Sym
  | .input => i | .tmp => [] | .repetitions => a | .stride => b | .output => o

private def body : StackProg Cell Sym :=
  .seq (popProg repetitions) (copyProg stride output tmp)

private def test (h : Cell → Option Sym) := decide (h repetitions = some .one)

private theorem run_loop (a b : ℕ) (o : List Sym) :
    (StackProg.loop test body).Exec (reg [] (Code.code a) (digits b) o)
      (reg [] (Code.code (0:ℕ)) (digits b) (digits (a*b) ++ o))
      ((6*b+7)*a+1) := by
  induction a generalizing o with
  | zero => simpa [digits] using (StackProg.Exec.loopFalse (test := test) (p := body)
      (s := reg [] (Code.code (0:ℕ)) (digits b) o) (by rfl))
  | succ a ih =>
    let st := reg [] (Code.code (a+1)) (digits b) o
    let nst := reg [] (Code.code a) (digits b) o
    have pop := (stack_basic_macros repetitions st).2.1
    have e : Function.update st repetitions (st repetitions).tail = nst := by
      funext j; cases j <;> simp [st,nst,reg,Code.code,List.replicate_succ]
    rw [e] at pop
    have cp := stack_copy stride output tmp (by decide) (by decide) (by decide) nst rfl
    have ec : Function.update nst output (nst stride ++ nst output) =
        reg [] (Code.code a) (digits b) (digits b ++ o) := by funext j; cases j <;> rfl
    rw [ec] at cp
    have h := StackProg.Exec.loopTrue (test := test)
      (show test (fun k => (st k).head?) = true by simp [test,st,reg,Code.code,List.replicate_succ])
      (StackProg.Exec.seq pop cp) (ih (digits b ++ o))
    have len : (nst stride).length = b := by simp [nst,reg,digits]
    rw [len] at h
    rw [show (6*b+7)*(a+1)+1 = 1+(1+1+(6*b+3))+1+((6*b+7)*a+1) by rw [Nat.mul_succ] <;> omega]
    simpa only [body,st,Nat.succ_mul,digits,List.replicate_add,List.append_assoc] using h

private def pushN (r : Cell) (a : Sym) : ℕ → StackProg Cell Sym
  | 0 => .act (fun _ _ => .keep)
  | n+1 => .seq (pushProg r a) (pushN r a n)

private theorem pushN_run (r : Cell) (a : Sym) (n : ℕ) (s : Cell → List Sym) :
    (pushN r a n).Exec s (Function.update s r (List.replicate n a ++ s r)) (2*n+1) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Function.update_eq_self, Nat.mul_zero,Nat.zero_add]
    exact StackProg.Exec.act (fun (_ : Cell → Option Sym) (_ : Cell) => StackAct.keep) s
  | succ n ih =>
    have hp := (stack_basic_macros r s).1 a
    have e := StackProg.Exec.seq hp (ih (Function.update s r (a::s r)))
    simpa [pushN,Function.update_idem,List.replicate_succ',List.append_assoc,Nat.mul_add,Nat.add_assoc,
      Nat.add_left_comm,Nat.add_comm] using e

private def move : StackProg Cell Sym := transferProg input (fun j => decide (j=stride))

private def machine : StackProg Cell Sym :=
  .seq (CutField.cut input tmp repetitions .stop) <| .seq move <|
  .seq (popProg stride) <| .seq (pushN repetitions .one 3) <|
  .seq (pushProg output .stop) <| .seq (pushN output .one 2) (.loop test body)

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ, f (Code.code x) = Code.code (2+(3+x.1)*x.2)) ∧
    ∀ w, (¬ ∃ x : ℕ × ℕ, w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes input output (by decide) machine _ 100 2
  rintro ⟨a,b⟩
  let w := Code.code (a,b)
  let s := reg w [] [] []
  let t := reg (Code.code b) (Code.code a) [] []
  let q := reg [] (Code.code a) (.stop :: digits b) []
  let z := reg [] (Code.code a) (digits b) []
  have cut := CutField.cut_at input tmp repetitions (by decide) (by decide) (by decide) s .stop (digits a)
    (by simp [digits]) (Code.code b) (by simp [s,w,reg,Code.code,digits,List.append_assoc]) rfl
  have ec : Function.update (Function.update s input (Code.code b)) repetitions
      (digits a ++ .stop :: s repetitions) = t := by funext j; cases j <;> rfl
  rw [ec] at cut
  have tr := stack_transfer input (fun j => decide (j=stride)) t
  have et : transferStore input (fun j => decide (j=stride)) t = q := by
    funext j; cases j <;> simp [t,q,reg,Code.code,digits,transferStore]
  rw [et] at tr
  have pop := (stack_basic_macros stride q).2.1
  have ep : Function.update q stride (q stride).tail = z := by funext j; cases j <;> rfl
  rw [ep] at pop
  have bump := pushN_run repetitions .one 3 z
  let z' := reg [] (Code.code (3+a)) (digits b) []
  have eb : Function.update z repetitions (List.replicate 3 .one ++ z repetitions) = z' := by
    funext j; cases j <;> simp [z,z',reg,Code.code,List.replicate_add,List.append_assoc]
  rw [eb] at bump
  let t' := reg [] (Code.code (3+a)) (digits b) [.stop]
  have mark := (stack_basic_macros output z').1 Sym.stop
  have em : Function.update z' output (.stop :: z' output) = t' := by funext j; cases j <;> rfl
  rw [em] at mark
  have two := pushN_run output .one 2 t'
  have eo : Function.update t' output (List.replicate 2 .one ++ t' output) =
      reg [] (Code.code (3+a)) (digits b) (Code.code (2:ℕ)) := by funext j; cases j <;> rfl
  rw [eo] at two
  have h := StackProg.Exec.seq cut (.seq tr (.seq pop (.seq bump (.seq mark (.seq two
    (run_loop (3+a) b (Code.code (2:ℕ))))))))
  have ini : s = fun j => if j=input then w else [] := by funext j; cases j <;> rfl
  rw [ini] at h
  refine ⟨_,_,h,?_,?_⟩
  · simp [reg,digits,Code.code,Nat.add_comm 2, List.replicate_add,List.append_assoc]
  · have lw : w.length = a+b+2 := by simp [w,Code.code] <;> omega
    change _ ≤ 100*(w.length+1)^2
    rw [lw]; simp [t,reg,digits,Code.code,pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] <;>
      rw [Nat.mul_comm b a] <;> omega

/-- Generate the entire candidate field of the normalized graph election
from the test count and the number of voter rotations. -/
theorem candidates_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × ℕ, f (Code.code x) = Code.code
        ((List.range (5+x.1)).flatMap (cloneBlock x.2 0))) ∧
      ∀ w, (¬ ∃ x : ℕ × ℕ, w = Code.code x) → f w = [] := by
  obtain ⟨p,hp,pval,pbad⟩ := polytime
  obtain ⟨r,hr,rval,rbad⟩ := CandidateRange.polytime
  refine ⟨r ∘ p,polyTimeComputable_comp p r hp hr,?_,?_⟩
  · rintro ⟨m,N⟩
    simp only [Function.comp_apply,pval,rval]
    rw [show 5+m = 2+(3+m) by omega,CandidateRange.candidate_ids]
  · intro w hw
    simp only [Function.comp_apply,pbad w hw]
    apply rbad
    rintro ⟨n,h⟩
    have := congrArg List.length h
    simp [Code.code] at this

end VHC.YoungControl.CloneCount


namespace VHC.YoungControl.FieldCounts
open CookPvsNP
inductive Cell where | inp | tests | rotations | out | tmp
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {inp,tests,rotations,out,tmp}
  complete := by intro j; cases j <;> simp

private def store (w t r : List Sym) : Cell → List Sym
  | .inp => w | .tests => t | .rotations => r | .out | .tmp => []
private def code (n : ℕ) := Code.code n
private def push3 := StackProg.seq (pushProg rotations Sym.one)
  (.seq (pushProg rotations Sym.one) (pushProg rotations Sym.one))

private def takeAct (hit : Bool) (_ : Cell → Option Sym) : Cell → StackAct Sym
  | .inp => .pop | .tests => if hit then .push .one else .keep
  | _ => .keep

private def next (vertices : Bool) : StackProg Cell Sym :=
  .branch (fun h => decide (h inp = some .cons))
    (if vertices then .seq (.act (takeAct true)) push3 else .act (takeAct true))
    (.act (takeAct false))

private def beforeNil (h : Cell → Option Sym) :=
  (h inp).isSome && decide (h inp ≠ some .nil)

private theorem three (w : List Sym) (t r : ℕ) : push3.Exec (store w (code t) (code r))
    (store w (code t) (code (r+3))) 5 := by
  have push (d : ℕ) : (pushProg rotations Sym.one).Exec (store w (code t) (code d))
      (store w (code t) (code (d+1))) 1 := by
    have h := (stack_basic_macros rotations (store w (code t) (code d))).1 Sym.one
    convert h using 1; funext j; cases j <;> simp [store,code,Code.code,List.replicate_succ]
  exact .seq (push r) (.seq (push (r+1)) (push (r+2)))

private theorem next_run (verts : Bool) (x : Sym) (w : List Sym) (t r : ℕ) :
    ∃ n ≤ 8, (next verts).Exec (store (x::w) (code t) (code r))
      (store w (code (if x = .cons then t+1 else t))
        (code (if x = .cons ∧ verts = true then r+3 else r))) n := by
  have act (b : Bool) : (StackProg.act (takeAct b)).Exec (store (x::w) (code t) (code r))
      (store w (code (if b then t+1 else t)) (code r)) 1 := by
    convert StackProg.Exec.act _ _ using 1
    funext j; cases j <;> cases b <;> simp [StackProg.applyAct,takeAct,store,code,Code.code,StackAct.apply,List.replicate_succ]
  by_cases hx : x = .cons
  · subst x
    cases verts with
    | false => exact ⟨2,by decide,.branchTrue (by rfl) (act true)⟩
    | true => exact ⟨8,by decide,.branchTrue (by rfl) (.seq (act true) (three w (t+1) r))⟩
  · refine ⟨2,by decide,?_⟩
    unfold next
    apply StackProg.Exec.branchFalse (n := 1) (by simp [store,hx])
    simpa [hx] using act false

private def field (b : Bool) : StackProg Cell Sym :=
  .seq (.loop beforeNil (next b)) (popProg inp)

private theorem scan (v : Bool) (xs tail : List Sym) (t r : ℕ) (hn : Sym.nil ∉ xs) :
    ∃ n ≤ 10*xs.length+1, (StackProg.loop beforeNil (next v)).Exec
      (store (xs ++ .nil::tail) (code t) (code r))
      (store (.nil::tail) (code (t+xs.count .cons))
        (code (r+(if v then 3*(xs.count .cons) else 0)))) n := by
  induction xs generalizing t r with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa using (StackProg.Exec.loopFalse (p := next v) (test := beforeNil)
      (s := store (.nil::tail) (code t) (code r)) (by rfl))
  | cons x xs ih =>
    obtain ⟨k,hk,st⟩ := next_run v x (xs++ .nil::tail) t r
    obtain ⟨m,hm,rest⟩ := ih (if x = .cons then t+1 else t)
      (if x = .cons ∧ v = true then r+3 else r) (by simpa using fun h => hn (List.mem_cons_of_mem _ h))
    have run := StackProg.Exec.loopTrue (test := beforeNil)
      (show beforeNil (fun j => (store ((x::xs)++ .nil::tail) (code t) (code r) j).head?) = true by
        have h : x ≠ .nil := fun e => hn (by simp [e])
        simp [beforeNil,store,h]) st rest
    refine ⟨1+k+1+m,by simp only [List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega,?_⟩
    cases v <;> cases x <;> simpa [List.count_cons,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

private theorem field_run (v : Bool) (xs tail : List Sym) (t r : ℕ) (hn : Sym.nil ∉ xs) :
    ∃ n ≤ 10*xs.length+3, (field v).Exec (store (xs ++ .nil::tail) (code t) (code r))
      (store tail (code (t+xs.count .cons)) (code (r+(if v then 3*(xs.count .cons) else 0)))) n := by
  obtain ⟨k,hk,run⟩ := scan v xs tail t r hn
  let s := store (.nil::tail) (code (t+xs.count .cons)) (code (r+(if v then 3*(xs.count .cons) else 0)))
  have pop := (stack_basic_macros inp s).2.1
  have e : Function.update s inp (s inp).tail =
      store tail (code (t+xs.count .cons)) (code (r+(if v then 3*(xs.count .cons) else 0))) := by
    funext j; cases j <;> rfl
  rw [e] at pop
  exact ⟨_,by omega,StackProg.Exec.seq run pop⟩

private def payload {α : Type} [Code α] (L : List α) := L.flatMap (fun x => Sym.cons :: Code.code x)

private theorem markers {α : Type} [Code α] (L : List α)
    (ok : ∀ a : α, Sym.cons ∉ Code.code a ∧ Sym.nil ∉ Code.code a) :
    (payload L).count .cons = L.length ∧ Sym.nil ∉ payload L := by
  induction L with
  | nil => simp [payload]
  | cons a L ih =>
    have hz := List.count_eq_zero.mpr (ok a).1
    simp only [payload,List.flatMap_cons,List.cons_append,List.count_cons,List.count_append,
      List.length_cons,List.mem_cons,List.mem_append] at *
    simp_all [ok]

private def seed : StackProg Cell Sym :=
  .seq (.act (fun _ j => if j = tests ∨ j = rotations then .push .stop else .keep)) push3
private def machine : StackProg Cell Sym :=
  .seq seed <| .seq (field true) <| .seq (field true) <| .seq (field false)
    (GateOutput.build out tmp [.field tests,.field rotations])

def params (x : MemberAddInput) : ℕ × ℕ :=
  (x.1.length+x.2.1.length+x.2.2.1.length,3*(x.1.length+x.2.1.length+1))

theorem params_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : MemberAddInput, f (Code.code x) = Code.code (params x)) ∧
      ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes inp out (by decide) machine _ 100 1
  rintro ⟨V,U,E,k,v⟩
  let rest := Code.code (k,v)
  let w := Code.code (V,U,E,k,v)
  have num (a : ℕ) : Sym.cons ∉ Code.code a ∧ Sym.nil ∉ Code.code a := by simp [Code.code]
  have edge (e : ℕ × ℕ) : Sym.cons ∉ Code.code e ∧ Sym.nil ∉ Code.code e := by
    rcases e with ⟨a,b⟩; simp [Code.code]
  obtain ⟨vc,vn⟩ := markers V num
  obtain ⟨uc,un⟩ := markers U num
  obtain ⟨ec,en⟩ := markers E edge
  let s := store w [] []
  have init : seed.Exec s (store w (code 0) (code 3)) 7 := by
    have a : (StackProg.act (fun (_ : Cell → Option Sym) j => if j = tests ∨ j = rotations
        then .push .stop else .keep)).Exec s (store w (code 0) (code 0)) 1 := by
      convert StackProg.Exec.act _ s using 1
      funext j; cases j <;> rfl
    exact .seq a (three w 0 0)
  let vtail := Code.code U ++ (Code.code E ++ rest)
  let utail := Code.code E ++ rest
  have shape {α : Type} [Code α] (L : List α) (suf : List Sym) :
      payload L ++ .nil :: suf = Code.code L ++ suf := by
    change _ = (payload L ++ [.nil]) ++ suf
    simp [List.append_assoc]
  obtain ⟨i,hi,fi⟩ := field_run true (payload V) vtail 0 3 vn
  obtain ⟨j,hj,fj⟩ := field_run true (payload U) utail V.length (3 + 3*V.length) un
  obtain ⟨h,hh,fh⟩ := field_run false (payload E) rest (V.length+U.length) (3+3*V.length+3*U.length) en
  simp only [shape,vc,uc,ec,if_true,if_false,Nat.zero_add,Nat.add_zero] at fi fj fh
  let T := V.length+U.length+E.length
  let N := 3+3*V.length+3*U.length
  let finalSt := store rest (code T) (code N)
  obtain ⟨b,hb,build⟩ := GateOutput.build_exec out tmp (by decide) [.field tests,.field rotations] finalSt
    rfl (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
            rcases hz with rfl | rfl <;> simp [GateOutput.safe])
  have run := StackProg.Exec.seq init (.seq fi (.seq fj (.seq fh build)))
  have inpE : s = fun j => if j=inp then w else [] := by funext j; cases j <;> rfl
  rw [inpE] at run
  refine ⟨_,_,run,?_,?_⟩
  · simp [GateOutput.word,finalSt,store,params,code,T,N,Code.code,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · have lw : w.length = (payload V).length + (payload U).length + (payload E).length + rest.length + 3 := by
      simp [w,rest,payload,Code.code,List.length_append] <;> omega
    have vs : V.length ≤ (payload V).length := vc ▸ List.count_le_length ..
    have us : U.length ≤ (payload U).length := uc ▸ List.count_le_length ..
    have es : E.length ≤ (payload E).length := ec ▸ List.count_le_length ..
    simp [GateOutput.word,finalSt,store,code,Code.code,T,N,Nat.mul_add] at hb
    change _ ≤ 100*(w.length+1)^1
    rw [lw,pow_one] <;> omega

/-- All valid normalized graph inputs produce the exact candidate field
expected by the raw graph-to-election constructor. -/
theorem graph_candidates_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : MemberAddInput, f (Code.code x) =
        Code.code ((graphElection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1)) ∧
      ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := by
  obtain ⟨p,hp,pval,pbad⟩ := params_polytime
  obtain ⟨g,hg,gval,gbad⟩ := CloneCount.candidates_polytime
  refine ⟨g ∘ p,polyTimeComputable_comp p g hp hg,?_,?_⟩
  · rintro ⟨V,U,E,k,v⟩
    simp only [Function.comp_apply,pval,gval]
    simp [graphElection,params,graphTests,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      show ∀ a : ℕ, 3*a = 2*a+a by omega]
  · intro w hw
    simp only [Function.comp_apply,pbad w hw]
    apply gbad
    rintro ⟨⟨a,b⟩,h⟩
    have := congrArg List.length h
    simp [Code.code] at this

end VHC.YoungControl.FieldCounts



namespace VHC.YoungControl.AddEncodingBridge
open CookPvsNP EncodedPair

/-- Encode both voter profiles in their original order, with the registered
and addition-pool rotations prescribed by the raw graph construction. -/
def profiles (x : MemberAddInput) := ((raw x).2.1,(raw x).2.2.1)

theorem from_profiles (h : Computes (fun x => Code.code (profiles x))) :
    Computes (fun x => Code.code (graphAddElection x)) := by
  apply reduce
  have c : Computes (fun x => Code.code (raw x).1) := FieldCounts.graph_candidates_polytime
  have b : Computes (fun x : MemberAddInput => Code.code x.2.2.2.1) :=
    NormalizeGraph.projection .budget (by decide)
  have z : Computes (fun _ : MemberAddInput => Code.code (0 : ℕ)) := by
    apply StackGuard.compile_codes false true (by decide) (pushProg true .stop) _ 1 0
    intro x
    have e := (stack_basic_macros true (fun j => if j=false then Code.code x else ([] : List Sym))).1 Sym.stop
    exact ⟨_,_,e,rfl,by simp⟩
  have result := parallel c (parallel h (parallel b z))
  convert result using 2
  rename_i x
  change _ ++ (_ ++ (_ ++ _)) = _ ++ ((_ ++ _) ++ _)
  rw [List.append_assoc] <;> rfl

end VHC.YoungControl.AddEncodingBridge

open VHC VHC.YoungControl
theorem solution : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ x : MemberAddInput, f (Code.code x) = Code.code (graphAddElection x)) ∧
    ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := AddEncodingBridge.from_profiles VHC.YoungControl.raw_voter_profiles_encoding_polytime
