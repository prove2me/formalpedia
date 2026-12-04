-- Prove2me | solution 1 for VHC.YoungControl.raw_voter_profiles_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T01:21:33.304278+00:00
-- url     : https://prove2.me/submissions/0a0840d0-d68e-4a12-aaea-81e88711d4ac

import Theorems.hex_bc.hex_15.Thm_VHC_YoungControl_clone_profile_encoding_polytime
import Theorems.hex_d3.hex_71.Thm_VHC_YoungControl_vertex_rankings_encoding_polytime
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer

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

end VHC.YoungControl.NormalizeGraph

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
namespace VHC.YoungControl.AddEncodingBridge
def raw (x : MemberAddInput) : GraphAddElection :=
  graphElection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def profiles (x : MemberAddInput) := ((raw x).2.1,(raw x).2.2.1)
end VHC.YoungControl.AddEncodingBridge
namespace VHC.YoungControl.ProfileRows
abbrev Descriptor := ℕ × ℕ × List ℕ
def expand (x : Descriptor) := x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)
theorem polytime : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ xs : List Descriptor, f (Code.code xs) = Code.code (xs.map expand)) ∧
    ∀ w, (¬ ∃ xs : List Descriptor, w = Code.code xs) → f w = [] := clone_profile_encoding_polytime
end VHC.YoungControl.ProfileRows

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

namespace VHC.YoungControl.GraphDescriptors
open CookPvsNP EncodedPair ProfileRows

def logicalProfiles (x : MemberAddInput) : List (List ℕ) × List (List ℕ) :=
  let t := graphTests (x.1++x.2.1) x.2.2.1
  let ballot := fun u => vertexBallot t (adjacentTo x.2.2.1 x.2.2.2.2 u) u
  let support := supportBallot t.length true ::
    List.replicate (2*(x.1.length+x.2.1.length+1)) (supportBallot t.length false)
  (support ++ x.1.map ballot,x.2.1.map ballot)

def inputs (pool : Bool) (x : MemberAddInput) : List Descriptor :=
  let ps := logicalProfiles x
  let N := ps.1.length+ps.2.length
  if pool then descriptors N ps.1.length ps.2 else descriptors N 0 ps.1

theorem exact_profiles (x : MemberAddInput) :
    ((inputs false x).map expand,(inputs true x).map expand) = AddEncodingBridge.profiles x := by
  let ps := logicalProfiles x
  change ((descriptors _ 0 ps.1).map expand,(descriptors _ ps.1.length ps.2).map expand) = _
  rw [descriptors_expand _ _ _ (by dsimp only [ps] <;> omega),descriptors_expand _ _ _ (by dsimp only [ps] <;> omega)]
  rcases x with ⟨V,U,E,k,v⟩
  simp [ps,logicalProfiles,AddEncodingBridge.profiles,AddEncodingBridge.raw,graphElection]

theorem from_descriptors (h : ∀ b, Computes (fun x => Code.code (inputs b x))) :
    Computes (fun x => Code.code (AddEncodingBridge.profiles x)) := by
  have side (b : Bool) := chain (F := inputs b) (h b) ProfileRows.polytime
    (by intro xs; simp [Code.code])
  have both := parallel (side false) (side true)
  convert both using 2
  rename_i x
  rw [← exact_profiles x]
  rfl

end VHC.YoungControl.GraphDescriptors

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

namespace VHC.YoungControl.ProfileCount
open CookPvsNP
private def st (w : List Sym) (k : ℕ) (j : Bool) := if j then Code.code k else w
private def live (h : Bool → Option Sym) := decide (h false ≠ some Sym.nil)
private def row (h : Bool → Option Sym) := decide (h false = some Sym.cons)
private def bump (count : Bool) (_ : Bool → Option Sym) (j : Bool) : StackAct Sym :=
  if j then if count then .push .one else .keep else .pop
private def body (b : Bool) : StackProg Bool Sym :=
  .seq (popProg false) (.seq (.loop live (popProg false)) (.act (bump b)))
private def block (b : Bool) : StackProg Bool Sym := .seq (.loop row (body b)) (popProg false)

private theorem skip (pre tail : List Sym) (k : ℕ) (h : Sym.nil ∉ pre) :
    (StackProg.loop live (popProg false)).Exec (st (pre ++ .nil::tail) k) (st (.nil::tail) k) (3*pre.length+1) := by
  induction pre with
  | nil => exact .loopFalse (by rfl)
  | cons x xs ih =>
    have hx : x ≠ .nil := by intro he; subst x; simp at h
    have q := (stack_basic_macros false (st ((x::xs) ++ .nil::tail) k)).2.1
    have eq : Function.update (st ((x::xs) ++ .nil::tail) k) false (xs ++ .nil::tail) = st (xs ++ .nil::tail) k := by
      funext j; cases j <;> rfl
    change (popProg false).Exec _ (Function.update _ false (xs ++ .nil::tail)) 1 at q
    rw [eq] at q
    have e := StackProg.Exec.loopTrue (test := live) (by simpa [st,live] using hx) q (ih (fun e => h (List.mem_cons_of_mem _ e)))
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

private theorem run (b : Bool) (ls : List (List ℕ)) (tail : List Sym) (k : ℕ) :
    ∃ n ≤ 10*(Code.code ls).length+3, (block b).Exec (st (Code.code ls ++ tail) k)
      (st tail (if b then k+ls.length else k)) n := by
  have lp (xs : List (List ℕ)) (m : ℕ) :
      ∃ n ≤ 10*(Code.code xs).length, (StackProg.loop row (body b)).Exec (st (Code.code xs ++ tail) m)
        (st (.nil::tail) (if b then m+xs.length else m)) n := by
    induction xs generalizing m with
    | nil => cases b <;> exact ⟨1,by decide,.loopFalse (by rfl)⟩
    | cons x xs ih =>
      let pre := x.flatMap (fun a => Sym.cons :: Code.code a)
      let rest := Code.code xs ++ tail
      have free : Sym.nil ∉ pre := by simp [pre,Code.code]
      have shape : Code.code (x::xs) = .cons :: (pre ++ .nil :: Code.code xs) := by simp [pre,Code.code,List.append_assoc]
      let src := st (.cons :: (pre ++ .nil::rest)) m
      have pop := (stack_basic_macros false src).2.1
      have ep : Function.update src false (src false).tail = st (pre ++ .nil::rest) m := by funext j; cases j <;> rfl
      rw [ep] at pop
      let m' := if b then m+1 else m
      have act : (StackProg.act (bump b)).Exec (st (.nil::rest) m) (st rest m') 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases b <;> rfl
      obtain ⟨n,hn,more⟩ := ih m'
      have e := StackProg.Exec.loopTrue (test := row) (show row (fun j => (src j).head?) = true by rfl)
        (StackProg.Exec.seq pop (.seq (skip _ _ _ free) act)) more
      refine ⟨1+(1+1+(3*pre.length+1+1+1))+1+n,?_,?_⟩
      · rw [shape]; simp [Nat.mul_add] at * <;> omega
      · cases b <;> simpa [body,m',shape,src,rest,List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using e
  obtain ⟨n,hn,l⟩ := lp ls k
  let m := if b then k+ls.length else k
  have p : (popProg false).Exec (st (.nil::tail) m) (st tail m) 1 := by
    convert (stack_basic_macros false _).2.1 using 1
    funext j; cases j <;> rfl
  exact ⟨n+1+1,by omega,.seq l p⟩

/-- Select either or both lists of rankings to count their voters. -/
theorem polytime (a b : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : List (List ℕ) × List (List ℕ), f (Code.code x) =
        Code.code ((if a then x.1.length else 0)+(if b then x.2.length else 0))) ∧
      ∀ w, (¬ ∃ x : List (List ℕ) × List (List ℕ), w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes false true (by decide) (.seq (pushProg true .stop) (.seq (block a) (block b))) _ 18 1
  rintro ⟨ls,rs⟩
  let w := Code.code (ls,rs)
  let ini := fun j : Bool => if j=false then w else []
  have pu := (stack_basic_macros true ini).1 Sym.stop
  have ie : Function.update ini true (.stop :: ini true) = st w 0 := by funext j; cases j <;> rfl
  rw [ie] at pu
  obtain ⟨n,hn,r⟩ := run a ls (Code.code rs) 0
  obtain ⟨k,hk,z⟩ := run b rs [] (if a then 0+ls.length else 0)
  simp only [List.append_nil] at z
  have all := StackProg.Exec.seq pu (.seq r z)
  refine ⟨_,_,all,?_,?_⟩
  · cases a <;> cases b <;> simp [st]
  · change _ ≤ 18*((Code.code ls ++ Code.code rs).length+1)^1
    simp only [pow_one,List.length_append] <;> omega

end VHC.YoungControl.ProfileCount

namespace VHC.YoungControl.GraphDescriptors
open CookPvsNP EncodedPair

/-- The remaining inputs are the logical voter rankings alone. Computing
rotation widths, assigning serials and expanding all clone blocks are included. -/
theorem from_logical
    (reg : Computes (fun x => Code.code (logicalProfiles x).1))
    (pool : Computes (fun x => Code.code (logicalProfiles x).2)) :
    Computes (fun x => Code.code (AddEncodingBridge.profiles x)) := by
  apply from_descriptors
  have pair : Computes (fun x => Code.code (logicalProfiles x)) := parallel reg pool
  have count (a b : Bool) := chain (F := logicalProfiles) pair (ProfileCount.polytime a b)
    (by rintro ⟨ls,rs⟩; simp [Code.code])
  let rs := fun x => (logicalProfiles x).1
  let ps := fun x => (logicalProfiles x).2
  have build (s d : MemberAddInput → ℕ) (ls : MemberAddInput → List (List ℕ))
      (hs : Computes (fun x => Code.code (s x))) (hd : Computes (fun x => Code.code (d x)))
      (hl : Computes (fun x => Code.code (ls x))) :
      Computes (fun x => Code.code (ProfileRows.descriptors (s x+d x) (s x) (ls x))) := by
    have f : Computes (fun x => Code.code (s x,d x,ls x)) := parallel hs (parallel hd hl)
    have h := chain (F := fun x => (s x,d x,ls x)) f SerialCode.polytime
      (by rintro ⟨i,j,x⟩; simp [Code.code])
    simpa only [SerialScan.annotate_eq] using h
  intro b
  cases b with
  | false =>
    have h := build (fun _ => 0) (fun x => (rs x).length+(ps x).length) rs
      (by simpa using count false false) (by simpa [rs,ps] using count true true) reg
    simpa [inputs,rs,ps] using h
  | true =>
    have h := build (fun x => (rs x).length) (fun x => (ps x).length) ps
      (by simpa [rs] using count true false) (by simpa [ps] using count false true) pool
    simpa [inputs,rs,ps] using h

end VHC.YoungControl.GraphDescriptors

namespace VHC.YoungControl.GraphTestsCode
open CookPvsNP
inductive Cell where | src | acc | dst
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {src,acc,dst}
  complete := by intro j; cases j <;> simp
private def st (w r : List Sym) : Cell → List Sym
  | .src => w | .acc => r | .dst => []
private def isHead (a : Sym) (h : Cell → Option Sym) := decide (h src = some a)

private def takeAct (a : Sym) (_ : Cell → Option Sym) : Cell → StackAct Sym
  | .src => .pop | .acc => .push a | .dst => .keep
private theorem take_run (a x : Sym) (w r : List Sym) :
    (StackProg.act (takeAct a)).Exec (st (x::w) r) (st w (a::r)) 1 := by
  convert StackProg.Exec.act _ _ using 1
  funext j; cases j <;> rfl
private theorem push_run (a : Sym) (w r : List Sym) :
    (pushProg acc a).Exec (st w r) (st w (a::r)) 1 := by
  convert (stack_basic_macros acc (st w r)).1 a using 1
  funext j; cases j <;> rfl

private def unary : StackProg Cell Sym :=
  .seq (.loop (isHead .one) (.act (takeAct .one))) (.act (takeAct .stop))

private theorem unary_run (x : ℕ) (w r : List Sym) :
    unary.Exec (st (Code.code x ++ w) r) (st w ((Code.code x).reverse ++ r)) (3*x+3) := by
  let digs := fun n => List.replicate n Sym.one
  have loop (n : ℕ) (s : List Sym) :
      (StackProg.loop (isHead .one) (.act (takeAct .one))).Exec (st (digs n ++ .stop::w) s)
        (st (.stop::w) (digs n ++ s)) (3*n+1) := by
    induction n generalizing s with
    | zero => exact .loopFalse (by rfl)
    | succ n ih =>
      have e := StackProg.Exec.loopTrue (test := isHead .one) (by rfl)
        (take_run .one .one (digs n ++ .stop::w) s) (ih (.one::s))
      have same : List.replicate n Sym.one ++ .one::s = .one :: (List.replicate n Sym.one ++ s) := by
        calc
          _ = List.replicate (n+1) Sym.one ++ s := by rw [List.replicate_succ']; simp [List.append_assoc]
          _ = _ := by rw [List.replicate_succ]; rfl
      simpa [digs,List.replicate_succ,same,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e
  have e := StackProg.Exec.seq (loop x r) (take_run .stop .stop w (digs x ++ r))
  simpa [unary,digs,Code.code,List.append_assoc] using e

private def beginRow : StackProg Cell Sym := .seq (.act (takeAct .cons)) (pushProg acc .cons)
private def singletonRow : StackProg Cell Sym := .seq beginRow (.seq unary (pushProg acc .nil))
private def pairRow : StackProg Cell Sym := .seq beginRow (.seq unary (.seq (pushProg acc .cons) (.seq unary (pushProg acc .nil))))

private def item {α : Type} [Code α] (a : α) := Sym.cons :: Code.code a

private theorem start (w r : List Sym) : beginRow.Exec (st (.cons::w) r) (st w (.cons::.cons::r)) 3 :=
  .seq (take_run ..) (push_run ..)

private theorem singleton_run (x : ℕ) (w r : List Sym) :
    ∃ t ≤ 8*(item x).length+5, singletonRow.Exec (st (item x ++ w) r)
      (st w ((item [x]).reverse ++ r)) t := by
  have e := StackProg.Exec.seq (start (Code.code x ++ w) r) (.seq (unary_run x w (.cons::.cons::r)) (push_run .nil _ _))
  refine ⟨3+1+(3*x+3+1+1),?_,?_⟩
  · simp [item,Code.code] <;> omega
  · simpa [singletonRow,item,Code.code,List.append_assoc,List.reverse_append] using e

private theorem pair_run (p : ℕ × ℕ) (w r : List Sym) :
    ∃ t ≤ 8*(item p).length+5, pairRow.Exec (st (item p ++ w) r)
      (st w ((item [p.1,p.2]).reverse ++ r)) t := by
  obtain ⟨a,b⟩ := p
  let bs := Code.code b ++ w
  let z := (Code.code a).reverse ++ .cons::.cons::r
  have e := StackProg.Exec.seq (start (Code.code a ++ bs) r) (.seq (unary_run a bs (.cons::.cons::r))
    (.seq (push_run .cons bs z) (.seq (unary_run b w (.cons::z)) (push_run .nil _ _))))
  refine ⟨3+1+(3*a+3+1+(1+1+(3*b+3+1+1))),?_,?_⟩
  · simp [item,Code.code] <;> omega
  · simpa [pairRow,item,bs,z,Code.code,List.append_assoc,List.reverse_append] using e

private def field (p : StackProg Cell Sym) : StackProg Cell Sym := .seq (.loop (isHead .cons) p) (popProg src)
private def data {α : Type} [Code α] (xs : List α) := xs.flatMap item

private theorem field_run {α : Type} [Code α] (p : StackProg Cell Sym) (g : α → List ℕ)
    (step : ∀ x w r, ∃ t ≤ 8*(item x).length+5, p.Exec (st (item x ++ w) r) (st w ((item (g x)).reverse ++ r)) t)
    (xs : List α) (w r : List Sym) :
    ∃ t ≤ 16*(Code.code xs).length+3, (field p).Exec (st (Code.code xs ++ w) r)
      (st w ((data (xs.map g)).reverse ++ r)) t := by
  have loop (l : List α) (s : List Sym) :
      ∃ t ≤ 16*(data l).length+1, (StackProg.loop (isHead .cons) p).Exec (st (Code.code l ++ w) s)
        (st (.nil::w) ((data (l.map g)).reverse ++ s)) t := by
    induction l generalizing s with
    | nil => exact ⟨1,by simp [data],.loopFalse (by rfl)⟩
    | cons x l ih =>
      obtain ⟨a,ha,h⟩ := step x (Code.code l ++ w) s
      obtain ⟨b,hb,q⟩ := ih ((item (g x)).reverse ++ s)
      have e := StackProg.Exec.loopTrue (test := isHead .cons) (show isHead .cons (fun j => (st (item x ++ (Code.code l ++ w)) s j).head?) = true from rfl) h q
      refine ⟨1+a+1+b,?_,?_⟩
      · have pos : 1 ≤ (item x).length := by simp [item]
        simp only [data,List.flatMap_cons,List.length_append] at hb ⊢ <;> omega
      · have shape : Code.code (x::l) = item x ++ Code.code l := by simp [item,Code.code,List.append_assoc]
        simpa [shape,data,List.reverse_append,List.append_assoc] using e
  obtain ⟨k,hk,h⟩ := loop xs r
  let r' := (data (xs.map g)).reverse ++ r
  have pop : (popProg src).Exec (st (.nil::w) r') (st w r') 1 := by
    convert (stack_basic_macros src (st (.nil::w) r')).2.1 using 1
    funext j; cases j <;> rfl
  have len : (Code.code xs).length=(data xs).length+1 := by change (data xs ++ [Sym.nil]).length=_; simp
  exact ⟨k+1+1,by omega,.seq h pop⟩

private def machine : StackProg Cell Sym :=
  .seq (field singletonRow) <| .seq (field singletonRow) <| .seq (field pairRow) <|
  .seq (pushProg acc .nil) (transferProg acc (fun j => decide (j=dst)))

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List ℕ × List (ℕ × ℕ), f (Code.code x) =
      Code.code (graphTests (x.1++x.2.1) x.2.2)) ∧
    ∀ w, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes src dst (by decide) machine _ 60 1
  rintro ⟨V,U,E⟩
  let g := fun (a : ℕ) => [a]
  let e := fun (p : ℕ × ℕ) => [p.1,p.2]
  let v := (data (V.map g)).reverse
  let u := (data (U.map g)).reverse ++ v
  let z := (data (E.map e)).reverse ++ u
  obtain ⟨i,hi,vi⟩ := field_run _ g singleton_run V (Code.code U ++ Code.code E) []
  simp only [List.append_nil] at vi
  obtain ⟨j,hj,uj⟩ := field_run _ g singleton_run U (Code.code E) v
  obtain ⟨k,hk,ek⟩ := field_run _ e pair_run E [] u
  simp only [List.append_nil] at ek
  let fin := st [] (Sym.nil::z)
  have tr := stack_transfer acc (fun j => decide (j=dst)) fin
  have run := StackProg.Exec.seq vi (.seq uj (.seq ek (.seq (push_run .nil [] z) tr)))
  have ini : st (Code.code V ++ (Code.code U ++ Code.code E)) [] =
      fun j => if j=src then Code.code (V,U,E) else [] := by funext j; cases j <;> rfl
  rw [ini] at run
  refine ⟨_,_,run,?_,?_⟩
  · simp [transferStore,fin,st,z,u,v,g,e,data,graphTests,Code.code,List.append_assoc]
    rfl
  · have single (l : List ℕ) : (data (l.map g)).length ≤ 3*(data l).length := by
      induction l with
      | nil => decide
      | cons a l ih => simp [data,item,g,Code.code,List.length_append] at * <;> omega
    have pair (l : List (ℕ × ℕ)) : (data (l.map e)).length ≤ 3*(data l).length := by
      induction l with
      | nil => decide
      | cons a l ih => rcases a with ⟨a,b⟩; simp [data,item,e,Code.code,List.length_append] at * <;> omega
    have len {α : Type} [Code α] (l : List α) : (Code.code l).length=(data l).length+1 := by
      change (data l ++ [Sym.nil]).length=_; simp
    have size : (Code.code (V,U,E)).length = (Code.code V).length+(Code.code U).length+(Code.code E).length := by
      change (Code.code V ++ (Code.code U ++ Code.code E)).length=_; simp [Nat.add_assoc]
    have ls := single V; have lt := single U; have le := pair E
    rw [size,pow_one]
    simp only [fin,st,z,u,v,List.length_cons,List.length_reverse,List.length_append,len] at * <;> omega

end VHC.YoungControl.GraphTestsCode

namespace VHC.YoungControl.PrependSupport
open CookPvsNP

inductive Cell where | input | tmp | count | ballot | out
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {input,tmp,count,ballot,out}
  complete := by intro j; cases j <;> simp

private def st (w c l a : List Sym) : Cell → List Sym
  | .input => w | .tmp => [] | .count => c | .ballot => l | .out => a
private def row := (copyProg (A := Sym) ballot out tmp).seq (pushProg out .cons)
private def two := row.seq row
private def more (h : Cell → Option Sym) := decide (h count = some Sym.one)
private def loop := StackProg.loop more ((popProg count).seq two)

private theorem once (w c l a : List Sym) : row.Exec (st w c l a)
    (st w c l (.cons :: (l++a))) (6*l.length+5) := by
  have cp := stack_copy ballot out tmp (by decide) (by decide) (by decide) (st w c l a) rfl
  have eq : Function.update (st w c l a) out (l++a) = st w c l (l++a) := by funext j; cases j <;> rfl
  change (copyProg ballot out tmp).Exec _ (Function.update _ out (l++a)) _ at cp
  rw [eq] at cp
  have pu := (stack_basic_macros out (st w c l (l++a))).1 Sym.cons
  have ep : Function.update (st w c l (l++a)) out (.cons :: (l++a)) = st w c l (.cons :: (l++a)) := by
    funext j; cases j <;> rfl
  change (pushProg out Sym.cons).Exec _ (Function.update _ out (.cons :: (l++a))) 1 at pu
  rw [ep] at pu
  exact .seq cp pu

private theorem twice (w c : List Sym) (L : List ℕ) (ls : List (List ℕ)) : two.Exec
    (st w c (Code.code L) (Code.code ls)) (st w c (Code.code L) (Code.code (L::L::ls)))
    (12*(Code.code L).length+11) := by
  have shape (z : List (List ℕ)) : Sym.cons :: (Code.code L ++ Code.code z) = Code.code (L::z) := by
    simp [Code.code,List.append_assoc]
  have e := once w c (Code.code L) (Code.code ls)
  rw [shape] at e
  have e' := once w c (Code.code L) (Code.code (L::ls))
  rw [shape] at e'
  rw [show 12*(Code.code L).length+11 = (6*(Code.code L).length+5)+1+(6*(Code.code L).length+5) by omega]
  exact .seq e e'

private theorem repeats (w : List Sym) (n : ℕ) (L : List ℕ) (ls : List (List ℕ)) : loop.Exec
    (st w (Code.code n) (Code.code L) (Code.code ls))
    (st w (Code.code (0:ℕ)) (Code.code L) (Code.code (List.replicate (2*n) L ++ ls)))
    ((12*(Code.code L).length+15)*n+1) := by
  induction n generalizing ls with
  | zero => simpa [loop] using (StackProg.Exec.loopFalse (test := more) (p := (popProg count).seq two)
      (s := st w (Code.code (0:ℕ)) (Code.code L) (Code.code ls)) (by rfl))
  | succ n ih =>
    let src := st w (Code.code (n+1)) (Code.code L) (Code.code ls)
    have pop := (stack_basic_macros count src).2.1
    have eq : Function.update src count (src count).tail = st w (Code.code n) (Code.code L) (Code.code ls) := by
      funext j; cases j <;> rfl
    rw [eq] at pop
    have e := StackProg.Exec.loopTrue (test := more) (show more (fun j => (src j).head?) = true by rfl)
      (StackProg.Exec.seq pop (twice w (Code.code n) L ls)) (ih (L::L::ls))
    have shape : List.replicate (2*(n+1)) L ++ ls = List.replicate (2*n) L ++ (L::L::ls) := by
      rw [Nat.mul_succ,List.replicate_add,List.append_assoc]; rfl
    rw [shape,Nat.mul_succ]
    unfold loop at *
    convert e using 1 <;> first | rfl | omega

private def machine : StackProg Cell Sym :=
  .seq (CutField.cut input tmp count .stop) <| .seq (CutField.cut input tmp ballot .nil) <|
  .seq (copyProg input out tmp) <| .seq two loop

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List ℕ × List (List ℕ), f (Code.code x) =
      Code.code (List.replicate (2*(x.1+1)) x.2.1 ++ x.2.2)) ∧
    ∀ w, (¬ ∃ x : ℕ × List ℕ × List (List ℕ), w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes input out (by decide) machine _ 95 2
  rintro ⟨n,L,ls⟩
  let w := Code.code (n,L,ls)
  let rank := L.flatMap (fun x => Sym.cons :: Code.code x)
  let digits := List.replicate n Sym.one
  let src := st w [] [] []
  let rest := Code.code L ++ Code.code ls
  have en : Code.code n=digits++[Sym.stop] := rfl
  have el : Code.code L=rank++[Sym.nil] := rfl
  have c := CutField.cut_at input tmp count (by decide) (by decide) (by decide) src .stop digits (by simp [digits]) rest
    (by change (digits++[Sym.stop])++rest=_; simp) rfl
  have ec : Function.update (Function.update src input rest) count (digits++ .stop :: src count) = st rest (Code.code n) [] [] := by
    funext j; cases j <;> rfl
  rw [ec] at c
  let s := st rest (Code.code n) [] []
  have b := CutField.cut_at input tmp ballot (by decide) (by decide) (by decide) s .nil rank
    (by simp [rank,Code.code]) (Code.code ls) (by change (rank++[Sym.nil])++_=_; simp) rfl
  let t := st (Code.code ls) (Code.code n) (Code.code L) []
  have eb : Function.update (Function.update s input (Code.code ls)) ballot (rank ++ .nil :: s ballot) = t := by
    funext j; cases j <;> rfl
  rw [eb] at b
  have cp := stack_copy input out tmp (by decide) (by decide) (by decide) t rfl
  have eq : Function.update t out (t input ++ t out) = st (Code.code ls) (Code.code n) (Code.code L) (Code.code ls) := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eq] at cp
  have all := StackProg.Exec.seq c (.seq b (.seq cp (.seq (twice _ _ L ls) (repeats _ n L (L::L::ls)))))
  have ini : src = fun j => if j=input then w else [] := by funext j; cases j <;> rfl
  rw [ini] at all
  refine ⟨_,_,all,?_,?_⟩
  · change Code.code (List.replicate (2*n) L ++ (L::L::ls)) = Code.code (List.replicate (2*(n+1)) L ++ ls)
    rw [Nat.mul_succ,List.replicate_add,List.append_assoc]; rfl
  · let M := w.length+1
    have size : M = n+rank.length+(Code.code ls).length+3 := by
      change ((digits++[Sym.stop])++((rank++[Sym.nil])++Code.code ls)).length+1=_; simp [digits] <;> omega
    have len : (Code.code L).length=rank.length+1 := by simp [el]
    have hm := Nat.mul_le_mul (show 12*(Code.code L).length+15 ≤ 27*M by omega) (show n≤M by omega)
    have mm : M ≤ M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    change 6*digits.length+8+1+(6*rank.length+8+1+(6*(Code.code ls).length+3+1+
      (12*(Code.code L).length+11+1+((12*(Code.code L).length+15)*n+1)))) ≤ 95*M^2
    rw [Nat.mul_assoc,← pow_two] at hm
    simp only [digits,List.length_replicate] <;> omega

end VHC.YoungControl.PrependSupport

namespace VHC.YoungControl.VertexProfilesBridge
open CookPvsNP EncodedPair NormalizeGraph GraphDescriptors

abbrev Input := ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ
def rows (q : Input) := q.2.2.2.map (fun u => vertexBallot q.2.2.1 (adjacentTo q.2.1 q.1 u) u)

/-- Only the uniform iteration over the selected vertices is assumed. The
registered supporters, graph tests, ordering and physical encoding are constructed. -/
theorem reduce (vertexRows : Computes (fun q => Code.code (rows q))) :
    Computes (fun x => Code.code (AddEncodingBridge.profiles x)) := by
  let test := fun x : MemberAddInput => graphTests (x.1++x.2.1) x.2.2.1
  let select := fun (b : Bool) (x : MemberAddInput) => if b then x.2.1 else x.1
  let q := fun (b : Bool) (x : MemberAddInput) => (x.2.2.2.2,x.2.2.1,test x,select b x)
  let count := fun x : MemberAddInput => x.1.length+x.2.1.length
  have V := projection .registered (by decide)
  have U := projection .pool (by decide)
  have E := projection .edges (by decide)
  have v := projection .preferred (by decide)
  have htest : Computes (fun x => Code.code (test x)) :=
    chain (F := fun x : MemberAddInput => (x.1,x.2.1,x.2.2.1)) (parallel V (parallel U E))
      GraphTestsCode.polytime (by rintro ⟨a,b,c⟩; simp [Code.code])
  have side (b : Bool) : Computes (fun x => Code.code (rows (q b x))) := by
    have sel : Computes (fun x => Code.code (select b x)) := by cases b <;> first | exact V | exact U
    exact chain (F := q b) (parallel v (parallel E (parallel htest sel))) vertexRows
      (by rintro ⟨a,b,c,d⟩; simp [Code.code])
  have m : Computes (fun x => Code.code (test x).length) := by
    have h := chain (F := fun x => (test x,test x)) (parallel htest htest) (ProfileCount.polytime true false)
      (by rintro ⟨ls,rs⟩; simp [Code.code])
    simpa using h
  have n : Computes (fun x => Code.code (count x)) := by
    have h := chain (F := fun x => (rows (q false x),rows (q true x))) (parallel (side false) (side true))
      (ProfileCount.polytime true true) (by rintro ⟨ls,rs⟩; simp [Code.code])
    simpa [count,rows,q,select] using h
  have sup (b : Bool) : Computes (fun x => Code.code (supportBallot (test x).length b)) :=
    chain (F := fun x => (test x).length) m (SupportCode.polytime b) (by intro i; simp [Code.code])
  have body := chain (F := fun x => (count x,supportBallot (test x).length false,rows (q false x)))
    (parallel n (parallel (sup false) (side false))) PrependSupport.polytime
    (by rintro ⟨a,b,c⟩; simp [Code.code])
  have tag : Computes (fun _ : MemberAddInput => [Sym.cons]) := by
    apply StackGuard.compile_codes false true (by decide) (pushProg true .cons) _ 1 0
    intro x
    exact ⟨_,_,(stack_basic_macros true _).1 _,rfl,by simp⟩
  apply from_logical _ (side true)
  have all := parallel tag (parallel (sup true) body)
  convert all using 2
  rename_i x
  simp [logicalProfiles,rows,q,test,count,select,Code.code,List.append_assoc]

end VHC.YoungControl.VertexProfilesBridge
open VHC VHC.YoungControl
theorem solution : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ x : MemberAddInput, let y := graphElection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
                           f (Code.code x) = Code.code (y.2.1, y.2.2.1)) ∧
    ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := VertexProfilesBridge.reduce vertex_rankings_encoding_polytime
