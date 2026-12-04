-- Prove2me | solution 1 for VHC.dodgson_ccac
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T04:48:06.08962+00:00
-- url     : https://prove2.me/submissions/393f3ba4-c984-4bec-b84b-3ffaa6623949

import Theorems.hex_67.hex_e6.Thm_VHC_dodgson_ccac_sigma2
import Theorems.hex_ab.hex_65.Thm_VHC_dodgson_ccac_construction_correct
import Definitions.hex_82.hex_8c.Def_VHC_DodControl
import Definitions.hex_52.hex_31.Def_VHC_VCMA
import Definitions.hex_c4.hex_3d.Def_VHC_KemCCAC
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
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible
import Mathlib.Data.Nat.Pairing
import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
import Definitions.hex_a9.hex_b5.Def_VHC_KemPCCAV


namespace VHC.VCMAWord
open BudgetCoreExchange
abbrev RawLit := ℕ × ℕ × ℕ
abbrev Term := List RawLit
abbrev Terms := List Term
abbrev Formula := ℕ × ℕ × Terms
abbrev Graph := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ
/-- Raw fields are the variable kind, the variable index, and the sign. -/
def literal {n m : ℕ} (l : Lit n m) : RawLit := match l.1 with
  | .inl i => (0,i.val,l.2.toNat)
  | .inr j => (1,j.val,l.2.toNat)
def forget (φ : DNF) : Formula := (φ.n,φ.m,φ.terms.map (List.map literal))
def varCodes (n m : ℕ) := (List.range n).map (Nat.pair 0) ++ (List.range m).map (Nat.pair 1)
def lit (v b : ℕ) := Nat.pair 0 (Nat.pair v b)
def prime (v b : ℕ) := Nat.pair 4 (Nat.pair v b)
def opposite (l : RawLit) := lit (Nat.pair l.1 l.2.1) (if l.2.2=0 then 1 else 0)
def gverts (l : Term) (a : ℕ) := VCMA.dV a :: (List.range l.length).map (VCMA.cV a)
def ledges (a : ℕ) (l : Term) (u : ℕ) :=
  (VCMA.cV a u,VCMA.dV a) :: (VCMA.cV a u,opposite (l.getD u (0,0,0))) ::
    ((List.range l.length).filter (fun j => u<j)).map (fun j => (VCMA.cV a u,VCMA.cV a j))
def gedges (l : Term) (a : ℕ) :=
  (VCMA.dV a,VCMA.hatV) :: (List.range l.length).flatMap (ledges a l)
def main (n m : ℕ) (ts : Terms) :=
  (varCodes n m).flatMap (fun v => [lit v 1, lit v 0]) ++ [VCMA.hatV] ++
    (List.range ts.length).flatMap (fun a => gverts (ts.getD a []) a)
def added (n : ℕ) := (List.range n).flatMap (fun i => [prime i 1, prime i 0])
def edgeList (n m : ℕ) (ts : Terms) :=
  (varCodes n m).map (fun v => (lit v 1,lit v 0)) ++
    (List.range n).flatMap (fun i => [(prime i 1,lit (Nat.pair 0 i) 1),(prime i 0,lit (Nat.pair 0 i) 0)]) ++
    (List.range ts.length).flatMap (fun a => gedges (ts.getD a []) a)
def graph (x : Formula) : Graph := (main x.1 x.2.1 x.2.2,added x.1,edgeList x.1 x.2.1 x.2.2,x.1,VCMA.hatV)

private theorem vars (φ : DNF) : (VCMA.vars φ).map VCMA.varCode=varCodes φ.n φ.m := by
  unfold VCMA.vars varCodes
  rw [←List.map_coe_finRange_eq_range (n := φ.n),←List.map_coe_finRange_eq_range (n := φ.m)]
  simp only [List.map_append,List.map_map]
  rfl

private theorem opp {n m : ℕ} (l : Lit n m) : opposite (literal l)=VCMA.litV l.1 (!l.2) := by
  rcases l with ⟨v,b⟩; cases v <;> cases b <;> rfl

private theorem blockE (φ : DNF) (a : Fin φ.terms.length) :
    gedges ((VCMA.term φ a).map literal) a=VCMA.gadgetE φ a := by
  let t := VCMA.term φ a
  change gedges (t.map literal) a=_
  unfold gedges VCMA.gadgetE
  simp only [List.length_map]
  congr 1
  rw [← List.map_coe_finRange_eq_range (n := t.length),List.flatMap_map]
  apply congrArg (fun f => (List.finRange t.length).flatMap f)
  funext i
  change ledges a (t.map literal) i=_
  have atI : (t.map literal).getD i (0,0,0)=literal t[i] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  simp only [ledges,atI,opp,List.length_map]
  congr 1; congr 1
  rw [← List.map_coe_finRange_eq_range (n := t.length),List.filter_map,List.map_map]
  rfl

theorem agrees (φ : DNF) : graph (forget φ)=VCMA.inst φ := by
  have idx (i : Fin φ.terms.length) :
      (φ.terms.map (List.map literal)).getD i []=(VCMA.term φ i).map literal := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  have vertices : main φ.n φ.m (φ.terms.map (List.map literal))=VCMA.mainV φ := by
    unfold main VCMA.mainV
    rw [←vars,List.flatMap_map,List.length_map,←List.map_coe_finRange_eq_range (n := φ.terms.length),List.flatMap_map]
    simp only [Function.comp_apply,idx,gverts,VCMA.gadgetV,List.length_map]
    rfl
  have primes : added φ.n=VCMA.primes φ := by
    unfold added VCMA.primes; rw [←List.map_coe_finRange_eq_range,List.flatMap_map]; rfl
  have es : edgeList φ.n φ.m (φ.terms.map (List.map literal))=VCMA.edges φ := by
    unfold edgeList VCMA.edges
    rw [←vars,List.map_map,←List.map_coe_finRange_eq_range (n := φ.n),List.flatMap_map,List.length_map,
      ←List.map_coe_finRange_eq_range (n := φ.terms.length),List.flatMap_map]
    simp only [Function.comp_apply,idx,blockE]
    rfl
  exact Prod.ext vertices (Prod.ext primes (Prod.ext es rfl))
end VHC.VCMAWord


namespace VHC.DodgsonConstruction
open VCMAWord
abbrev I := ℕ × ℕ
def name (tag i j : ℕ) := Nat.pair tag (Nat.pair i j)
def p := name 0 0 0
def q := name 1 0 0
def blocker (v b : ℕ) := name 2 v b
def gate (v j : ℕ) := name 3 v j
def clause (i : ℕ) := name 4 i 0
def token (o : I) := name 5 o.1 o.2
def marker (v : ℕ) := name 6 v 0
def pFill (i : ℕ) := name 7 i 0
def qFill (i : ℕ) := name 8 i 0
def referee (i : ℕ) := name 9 i 0
def guard (bank i : ℕ) := name 10 bank i

def occs (x : Formula) : List I :=
  (List.range x.2.2.length).flatMap (fun i => (List.range (x.2.2.getD i []).length).map (fun j => (i,j)))
def raw (x : Formula) (o : I) : RawLit := (x.2.2.getD o.1 []).getD o.2 (0,0,0)
def yOcc (x : Formula) := (occs x).filter (fun o => decide ((raw x o).1=1))
def copies (x : Formula) := 3*x.1+1
def blockers (x : Formula) := (List.range x.1).flatMap (fun i => [blocker i 0,blocker i 1])
def gates (x : Formula) := (List.range x.1).flatMap (fun i => (List.range (copies x)).map (gate i))
def refs (x : Formula) := (List.range (x.1+1)).map referee
def coreQ (x : Formula) := (List.range x.2.2.length).map clause ++ (yOcc x).map token ++ (List.range x.2.1).map marker
def fillsP (x : Formula) := (List.range ((coreQ x).length+(refs x).length+2)).map pFill
def fillsQ (x : Formula) := (List.range ((gates x).length+1)).map qFill
def targetsP (x : Formula) := gates x ++ fillsP x
def targetsQ (x : Formula) := coreQ x ++ fillsQ x
/-- The preferred candidate must also pass the rival once. The rival must pass the preferred candidate and each referee once. -/
def bound (x : Formula) := (targetsP x).length+1
def bank (x : Formula) (j : ℕ) := (List.range (bound x+x.1+4)).map (guard j)
def ordinary (x : Formula) := blockers x ++ targetsP x ++ targetsQ x ++ ((List.range 4).flatMap (bank x))
def base (x : Formula) := bank x 0 ++ [p] ++ bank x 1 ++ [q] ++ bank x 2 ++
  refs x ++ blockers x ++ targetsP x ++ targetsQ x ++ bank x 3
def occurrenceMenu (x : Formula) (o : I) : List ℕ :=
  let l := raw x o
  [if l.1=0 then blocker l.2.1 l.2.2 else token o,clause o.1]
def variableMenu (x : Formula) (v b : ℕ) :=
  ((yOcc x).filter (fun o => decide (raw x o=(1,v,b)))).map token ++ [marker v]
def menusP (x : Formula) : List (List ℕ) :=
  (List.range x.1).flatMap (fun i => (List.range (copies x)).flatMap (fun j =>
    [[blocker i 0,gate i j],[blocker i 1,gate i j]])) ++ (fillsP x).map (fun c => [c])
def menusQ (x : Formula) : List (List ℕ) :=
  (occs x).map (occurrenceMenu x) ++ (List.range x.2.1).flatMap (fun v =>
    [variableMenu x v 0,variableMenu x v 1]) ++ (fillsQ x).map (fun c => [c])
def ballot (names : List ℕ) (preferred : ℕ) (upward : List ℕ) : List ℕ :=
  upward.reverse ++ [preferred] ++ names.filter (fun a => a≠preferred ∧ a∉upward)
def rows (x : Formula) : List (List ℕ) :=
  (menusP x).map (ballot (base x) p) ++ (menusQ x).map (ballot (base x) q) ++
    [ballot (base x) q [p]] ++ (refs x).map (fun d => ballot (base x) q [d])
def edges (x : Formula) : List (ℕ × ℕ) :=
  let o := ordinary x
  let ds := refs x
  ((o.filter (fun a => a∉targetsP x)).map (fun a => (p,a))) ++
  ((o.filter (fun a => a∉targetsQ x)).map (fun a => (q,a))) ++
  ds.flatMap (fun d => List.replicate (bound x-2) (p,d)) ++
  ds.flatMap (fun d => o.flatMap (fun a => List.replicate (bound x) (d,a))) ++
  (ds.product ds).filter (fun e => decide (e.1 < e.2))
def votes (x : Formula) := (rows x).flatMap (fun v => [v,v.reverse]) ++ Kem.mcVotes (base x) (edges x)
def addition (x : Formula) := ((base x).filter (fun a => a∉blockers x),blockers x,votes x,2*x.1,p)
def deletion (x : Formula) := (base x,votes x,x.1,p)
theorem score_gap (x : Formula) : (targetsQ x).length+(refs x).length+1+1=bound x := by
  simp only [bound,targetsP,targetsQ,fillsP,fillsQ,List.length_append,List.length_map,List.length_range] <;> omega
theorem referee_budget (x : Formula) : 3 ≤ bound x := by
  simp only [bound,targetsP,fillsP,List.length_append,List.length_map,List.length_range] <;> omega
end VHC.DodgsonConstruction


namespace VHC.DnfGraphWords
open VCMAWord
abbrev Desc := ℕ × ℕ × ℕ × ℕ × ℕ
def pin (i b : ℕ) : Desc := (0,i,b,0,0)
def anchor (j : ℕ) : Desc := (1,j,0,0,0)
def occ (i : ℕ) (l : RawLit) : Desc := (2,i,l.1,l.2.1,l.2.2)
def fill (i j k : ℕ) : Desc := (3,i,j,k,0)
def stateCode (s : Desc) := Nat.pair s.1 (Nat.pair s.2.1 (Nat.pair s.2.2.1 (Nat.pair s.2.2.2.1 s.2.2.2.2)))
theorem code_inj : Function.Injective stateCode := by
  rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ h
  simpa [stateCode,Nat.pair_eq_pair] using h
def vertices (x : Formula) : List Desc :=
  (List.range x.1).flatMap (fun i => [pin i 0,pin i 1]) ++ [anchor 0,anchor 1] ++
  (List.range x.2.2.length).flatMap (fun i => (x.2.2.getD i []).map (occ i)) ++
  (List.range x.1).flatMap (fun i => (List.range (x.1+1)).flatMap
    (fun j => (List.range (x.1+x.2.2.length)).map (fill i j)))
def pinLit (p a : Desc) : Bool :=
  !(a.2.2.1=0 && decide (a.2.2.2.1=p.2.1) && decide (a.2.2.2.2=p.2.2.1))
def literals (a b : Desc) : Bool := decide (a.2.1≠b.2.1) &&
  !(a.2.2.1=1 && decide (b.2.2.1=1) && decide (a.2.2.2.1=b.2.2.2.1) && decide (a.2.2.2.2≠b.2.2.2.2))
def adjacent (a b : Desc) : Bool :=
  if a.1=3 then
    if b.1=3 then decide (a.2.1=b.2.1) && decide (a.2.2.1=b.2.2.1)
    else decide (b.1=0) && decide (a.2.1=b.2.1)
  else if b.1=3 then decide (a.1=0) && decide (a.2.1=b.2.1)
  else if a.1=2 then
    if b.1=2 then literals a b else if b.1=0 then pinLit b a else true
  else if a.1=0 && decide (b.1=2) then pinLit a b else true
def arc (a b : Desc) : Bool := decide (stateCode a≠stateCode b) && adjacent a b
abbrev Instance := List ℕ × List (ℕ × ℕ) × ℕ × ℕ
def graph (x : Formula) : Instance :=
  let V := vertices x
  (V.map stateCode, ((V.product V).filter (fun p => arc p.1 p.2)).map (fun p => (stateCode p.1,stateCode p.2)),x.1,x.1+x.2.2.length+1)
end VHC.DnfGraphWords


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


namespace VHC.CookSequential
open CookPvsNP

/-- A finite-state sequential transducer emitting at most one letter at each step. -/
structure Transducer (A Q : Type) where
  start : Q
  step : Q → A → Q
  emit : Q → A → Option A

variable {A Q : Type} [Fintype Q] [DecidableEq Q] (T : Transducer A Q)
def output (q : Q) : List A → List A
  | [] => []
  | a::as => (T.emit q a).toList ++ output (T.step q a) as

inductive External where | input | rev | result
  deriving DecidableEq
instance : Fintype External where
  elems := {.input,.rev,.result}
  complete := by intro j; cases j <;> simp
private abbrev K (Q : Type) := External ⊕ Q
private abbrev i : K Q := .inl .input
private abbrev buf : K Q := .inl .rev
private abbrev o : K Q := .inl .result

private def st (tag : A) (q : Q) (xs r : List A) : K Q → List A
  | .inl .input => xs | .inl .rev => r | .inl .result => []
  | .inr j => if j=q then [tag] else []

private noncomputable def current (h : K Q → Option A) : Q :=
  if e : ∃ q, (h (.inr q)).isSome then e.choose else T.start

private theorem active (tag : A) (q : Q) (xs r : List A) :
    current T (fun j => (st tag q xs r j).head?)=q := by
  let yes : ∃ j, ((st tag q xs r (.inr j)).head?).isSome := ⟨q,by simp [st]⟩
  have unique (j : Q) (h : ((st tag q xs r (.inr j)).head?).isSome) : j=q := by
    by_contra ne
    simp only [st,if_neg ne,List.head?_nil,Option.isSome_none,Bool.false_eq_true] at h
  rw [current,dif_pos yes]
  exact unique _ yes.choose_spec

private noncomputable def act (tag : A) (h : K Q → Option A) (j : K Q) : StackAct A :=
  let q := current T h
  match h i with
  | none => .keep
  | some a => match j with
    | .inl .input => .pop
    | .inl .rev => match T.emit q a with | some b => .push b | none => .keep
    | .inl .result => .keep
    | .inr z => if z=T.step q a then (if z=q then .keep else .push tag) else .pop

private noncomputable def scan (tag : A) : StackProg (K Q) A :=
  .loop (fun h => (h i).isSome) (.act (act T tag))

private def endState (q : Q) : List A → Q
  | [] => q
  | a::xs => endState (T.step q a) xs

private theorem run (tag : A) (q : Q) (xs r : List A) :
    (scan T tag).Exec (st tag q xs r)
      (st tag (endState T q xs) [] ((output T q xs).reverse++r)) (3*xs.length+1) := by
  induction xs generalizing q r with
  | nil => exact .loopFalse (by rfl)
  | cons a xs ih =>
    let next := T.step q a
    let r' := (T.emit q a).toList ++ r
    have step : (StackProg.act (act T tag)).Exec (st tag q (a::xs) r) (st tag next xs r') 1 := by
      have e : StackProg.applyAct (act T tag) (st tag q (a::xs) r)=st tag next xs r' := by
        funext j
        simp only [StackProg.applyAct,act,active]
        rcases j with j|j
        · cases j <;> cases eq : T.emit q a <;> simp [st,i,r',eq,StackAct.apply]
        · change (if j=T.step q a then (if j=q then StackAct.keep else .push tag) else .pop).apply
              (if j=q then [tag] else []) = (if j=T.step q a then [tag] else [])
          split_ifs <;> rfl
      rw [← e]; exact .act _ _
    have endRun := ih next r'
    have l := StackProg.Exec.loopTrue (test := fun h : K Q → Option A => (h i).isSome) (by rfl) step endRun
    cases eq : T.emit q a <;> simpa [scan,r',next,output,endState,eq,List.reverse_cons,List.append_assoc,
      Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using l

theorem polytime [Fintype A] [DecidableEq A] (tag : A) : PolyTimeComputable (output T T.start) := by
  let machine : StackProg (K Q) A := .seq (pushProg (.inr T.start) tag)
    (.seq (scan T tag) (transferProg buf (fun j => decide (j=o))))
  obtain ⟨e,he⟩ := polynomial_absorb 6 1 6
  apply stack_program_polytime machine i o (output T T.start) e
  intro w
  let ini := fun j : K Q => if j=i then w else []
  have pu := (stack_basic_macros (.inr T.start) ini).1 tag
  have eq : Function.update ini (.inr T.start) (tag::ini (.inr T.start))=st tag T.start w [] := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases h : j=T.start
      · subst j; simp [st,ini,i]
      · have ne : (Sum.inr j : K Q) ≠ .inr T.start := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; simp [st,ini,i,h]
  rw [eq] at pu
  let q := endState T T.start w
  have l := run T tag T.start w []
  simp only [List.append_nil] at l
  let post := st tag q [] (output T T.start w).reverse
  have tr := stack_transfer buf (fun j : K Q => decide (j=o)) post
  have short (q : Q) (xs : List A) : (output T q xs).length≤xs.length := by
    induction xs generalizing q with
    | nil => rfl
    | cons a xs ih => cases eq : T.emit q a <;> simp [output,eq]; all_goals have := ih (T.step q a) <;> omega
  refine ⟨_,_,?_,StackProg.Exec.seq pu (.seq l tr),?_⟩
  · apply le_trans _ (he w.length)
    change 1+1+(3*w.length+1+1+(3*(output T T.start w).reverse.length+1)) ≤ _
    simp only [List.length_reverse,pow_one]; have := short T.start w <;> omega
  · simp [transferStore,buf,o,post,st]

/-- Emit a one-letter yes/no answer after consuming the entire input, including
the empty word. The two output symbols can be chosen in the input alphabet. -/
theorem classify_polytime [Fintype A] [DecidableEq A] (D : DFA A Q) (yes no : A) :
    ∃ f : List A → List A, PolyTimeComputable f ∧
      ∀ w, f w = [@ite A (w∈D.accepts) (Classical.propDecidable _) yes no] := by
  classical
  let T : Transducer A Q := ⟨D.start,D.step,fun _ _ => none⟩
  let finish : (K Q → Option A) → K Q → StackAct A := fun h j =>
    if j=o then .push (if current T h∈D.accept then yes else no) else .keep
  let prog := (pushProg (.inr D.start : K Q) yes).seq ((scan T yes).seq (.act finish))
  let f := fun w : List A => [if w∈D.accepts then yes else no]
  refine ⟨f,?_,fun _ => rfl⟩
  obtain ⟨e,he⟩ := polynomial_absorb 3 1 6
  apply stack_program_polytime prog i o f e
  intro w
  let ini := fun j : K Q => if j=i then w else []
  have pu := (stack_basic_macros (.inr D.start) ini).1 yes
  have eq : Function.update ini (.inr D.start) (yes::ini (.inr D.start))=st yes D.start w [] := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases h : j=D.start
      · subst j; simp [st,ini,i]
      · have ne : (Sum.inr j : K Q) ≠ .inr D.start := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; simp [st,ini,i,h]
  rw [eq] at pu
  have l := run T yes D.start w []
  let dst := st yes (endState T D.start w) [] ((output T D.start w).reverse++[])
  have judge := StackProg.Exec.act finish dst
  have eval (q : Q) (s : List A) : endState T q s=D.evalFrom q s := by
    induction s generalizing q with
    | nil => rfl
    | cons a s ih => exact ih (D.step q a)
  refine ⟨_,_,le_trans ?_ (he w.length),StackProg.Exec.seq pu (.seq l judge),?_⟩
  · simp only [pow_one] <;> omega
  · change (if o=o then StackAct.push (if current T (fun j => (dst j).head?)∈D.accept then yes else no) else .keep).apply (dst o) = f w
    have h := active T yes (endState T D.start w) [] ((output T D.start w).reverse++[])
    change current T (fun j => (dst j).head?)=_ at h
    rw [if_pos rfl,h,eval]; rfl

end VHC.CookSequential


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


namespace VHC.FieldProjection
open CookPvsNP CookSequential CodeScan
variable {α : Type} [Code α] (p : Reader α)

private def splitter (firstPart : Bool) : Transducer Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some k) => p.step k a
    | _ => q
  emit q a := match q with
    | some (some _) => if firstPart then some a else none
    | some none => if firstPart then none else some a
    | none => none

private theorem dead (s : List Sym) : (dfa p).evalFrom none s=none := by
  induction s with | nil => rfl | cons a s ih => exact ih

private theorem after (b : Bool) (t : List Sym) :
    output (splitter p b) (some none) t = (if b then [] else t) := by
  induction t with
  | nil => cases b <;> rfl
  | cons a t ih =>
    cases b <;> simp [output,splitter] at ih ⊢ <;> exact ih

private theorem split_correct (b : Bool) (s t : List Sym) (q : p.Q)
    (h : (dfa p).evalFrom (some (some q)) s=some none) :
    output (splitter p b) (some (some q)) (s++t) = (if b then s else t) := by
  induction s generalizing q with
  | nil => change some (some q) = some none at h; cases h
  | cons a s ih =>
    change (dfa p).evalFrom (p.step q a) s=some none at h
    cases e : p.step q a with
    | none => rw [e,dead] at h; cases h
    | some r =>
      cases r with
      | none =>
        cases s with
        | nil =>
          change (if b then some a else none).toList ++ output (splitter p b) (p.step q a) t = _
          rw [e,after]; cases b <;> rfl
        | cons y ys =>
          rw [e] at h
          change (dfa p).evalFrom none ys=some none at h
          rw [dead] at h; cases h
      | some k =>
        rw [e] at h
        change (if b then some a else none).toList ++ output (splitter p b) (p.step q a) (s++t) = _
        rw [e,ih k h]; cases b <;> rfl

/-- Drop or retain the first typed field. Every suffix is allowed, including
an ill-formed challenge word. The transducer has a total polynomial clock. -/
theorem polytime (p : Reader α) (b : Bool) : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    ∀ (a : α) (s : List Sym), f (Code.code a ++ s) = if b then Code.code a else s := by
  classical
  refine ⟨_,CookSequential.polytime (splitter p b) Sym.one,?_⟩
  intro a s
  have h : Code.code a ∈ (dfa p).accepts := by rw [← dfa_codes]; exact ⟨a,rfl⟩
  exact split_correct p b _ _ _ h

end VHC.FieldProjection


namespace VHC.CertificateWords
open CookPvsNP CookSequential

abbrev A := Option (Sym ⊕ Sym)
inductive Phase where | instanceWord | witness | challenge | invalid
  deriving DecidableEq
open Phase
instance : Fintype Phase where
  elems := {instanceWord,witness,challenge,invalid}
  complete := by intro j; cases j <;> simp

def left (w : List Sym) : List A := w.map (some ∘ Sum.inl)
def right (w : List Sym) : List A := w.map (some ∘ Sum.inr)
def triple (w y z : List Sym) : List A := left w ++ none :: (right y ++ none :: right z)

def next : Phase → A → Phase
  | .instanceWord, some (.inl _) => .instanceWord
  | .instanceWord, none => .witness
  | .witness, some (.inr _) => .witness
  | .witness, none => .challenge
  | .challenge, some (.inr _) => .challenge
  | _, _ => .invalid

def wireDFA : DFA A Phase where
  start := instanceWord
  step := next
  accept := {challenge}

private def suffix : Phase → List A → Prop
  | .invalid,_ => False
  | .challenge,s => ∃ z, s=right z
  | .witness,s => ∃ y z, s=right y ++ none :: right z
  | .instanceWord,s => ∃ w y z, s=triple w y z

private theorem syntax_spec (p : Phase) (s : List A) :
    wireDFA.evalFrom p s=challenge ↔ suffix p s := by
  induction s generalizing p with
  | nil =>
    cases p with
    | invalid => simp [suffix,wireDFA]
    | challenge => exact ⟨fun _ => ⟨[],rfl⟩,fun _ => rfl⟩
    | witness => constructor <;> intro h
                 · contradiction
                 · obtain ⟨y,z,h⟩ := h; cases y <;> simp [right] at h
    | instanceWord => constructor <;> intro h
                      · contradiction
                      · obtain ⟨w,y,z,h⟩ := h; cases w <;> simp [triple,left] at h
  | cons a s ih =>
    rw [DFA.evalFrom_cons,ih]
    cases p with
    | invalid => rfl
    | challenge =>
      constructor
      · rcases a with _|(x|x)
        · exact False.elim
        · exact False.elim
        · rintro ⟨z,rfl⟩; exact ⟨x::z,rfl⟩
      · rintro ⟨z,h⟩; cases z with
        | nil => contradiction
        | cons x z => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨z,rfl⟩
    | witness =>
      constructor
      · rcases a with _|(x|x)
        · rintro ⟨z,rfl⟩; exact ⟨[],z,rfl⟩
        · exact False.elim
        · rintro ⟨y,z,rfl⟩; exact ⟨x::y,z,rfl⟩
      · rintro ⟨y,z,h⟩; cases y with
        | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨z,rfl⟩
        | cons x y => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨y,z,rfl⟩
    | instanceWord =>
      constructor
      · rcases a with _|(x|x)
        · rintro ⟨y,z,rfl⟩; exact ⟨[],y,z,rfl⟩
        · rintro ⟨w,y,z,rfl⟩; exact ⟨x::w,y,z,rfl⟩
        · exact False.elim
      · rintro ⟨w,y,z,h⟩; cases w with
        | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨y,z,rfl⟩
        | cons x w => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨w,y,z,rfl⟩

theorem valid_in_P : {s | ∃ w y z, s=triple w y z} ∈ P A := by
  have e : {s | ∃ w y z, s=triple w y z} = wireDFA.accepts := by
    ext s; exact (syntax_spec instanceWord s).symm
  rw [e]; exact CookScan.dfa_in_P wireDFA

private def extract (which : Phase) : Transducer A Phase where
  start := instanceWord
  step := next
  emit q a := if q=which then match a with
    | some (.inl x) | some (.inr x) => some (some (.inr x))
    | none => none
    else none

private theorem scan_left (which : Phase) (w : List Sym) (s : List A) :
    output (extract which) instanceWord (left w ++ s) =
    (if instanceWord=which then right w else []) ++ output (extract which) instanceWord s := by
  induction w with
  | nil => by_cases e : instanceWord=which <;> simp [left,right,e]
  | cons x w ih =>
    change (if instanceWord=which then some (some (.inr x)) else none).toList ++
      output (extract which) instanceWord (left w++s) = _
    rw [ih]; by_cases e : instanceWord=which <;> simp [right,e]

private theorem scan_right (which q : Phase) (hq : q=witness ∨ q=challenge) (w : List Sym) (s : List A) :
    output (extract which) q (right w ++ s) =
    (if q=which then right w else []) ++ output (extract which) q s := by
  induction w with
  | nil => by_cases e : q=which <;> simp [right,e]
  | cons x w ih =>
    have step : (extract which).step q (some (.inr x))=q := by rcases hq with rfl|rfl <;> rfl
    change (if q=which then some (some (.inr x)) else none).toList ++
        output (extract which) ((extract which).step q (some (.inr x))) (right w++s) = _
    rw [step,ih]; by_cases e : q=which <;> simp [right,e]

private theorem on_triple (which : Phase) (w y z : List Sym) :
    output (extract which) instanceWord (triple w y z) =
    right (match which with | .instanceWord => w | .witness => y | .challenge => z | .invalid => []) := by
  rw [triple,scan_left]
  have sep (q : Phase) (s : List A) : output (extract which) q (none::s) = output (extract which) (next q none) s := by
    simp [output,extract]
  rw [sep]; change _ ++ output (extract which) witness (right y ++ none :: right z)=_
  rw [scan_right which witness (Or.inl rfl),sep]
  change _ ++ (_ ++ output (extract which) challenge (right z))=_
  rw [← List.append_nil (right z),scan_right which challenge (Or.inr rfl)]
  cases which <;> simp [output,right]

private theorem prepend_none : PolyTimeComputable (fun s : List A => none :: s) := by
  obtain ⟨e,he⟩ := polynomial_absorb 1 1 1
  apply stack_program_polytime (pushProg (K := Bool) false (none : A)) false false _ e
  intro w
  have p := (stack_basic_macros false (fun j : Bool => if j=false then w else [])).1 (none : A)
  exact ⟨_,1,(show 1≤1*(w.length+1)^1+1 by simp).trans (he w.length),p,by simp⟩

/-- Three separate polynomial Cook transducers project the raw instance,
existential witness, and universal challenge out of exactly the mission's
tagged encoding. They all halt on malformed inputs as well. -/
theorem projection (which : Phase) : ∃ f : List A → List Sym, PolyTimeComputable f ∧
    ∀ w y z, f (triple w y z)=match which with | .instanceWord => w | .witness => y | .challenge => z | .invalid => [] := by
  obtain ⟨decoder,hd,spec⟩ := polyTimeComputable_pairSnd Sym Sym
  let T := extract which
  exact ⟨_,polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _
    (CookSequential.polytime T (none : A)) prepend_none) hd,by
    intro w y z
    change decoder (none :: output (extract which) instanceWord (triple w y z))=_
    rw [on_triple]
    exact spec [] _⟩
open Classical in
theorem shapeFlag : ∃ f : List A → List Sym, PolyTimeComputable f ∧
    ∀ s, f s=[if ∃ w y z, s=triple w y z then Sym.one else .stop] := by
  classical
  obtain ⟨g,hg,sg⟩ := CookSequential.classify_polytime wireDFA (some (.inr Sym.one)) (some (.inr Sym.stop))
  obtain ⟨d,hd,sd⟩ := polyTimeComputable_pairSnd Sym Sym
  refine ⟨_,polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _ hg prepend_none) hd,?_⟩
  intro s
  change d (none :: g s)=_
  rw [sg]
  have shape : s∈wireDFA.accepts ↔ ∃ w y z, s=triple w y z := syntax_spec instanceWord s
  by_cases h : ∃ w y z, s=triple w y z
  · rw [if_pos (shape.2 h),if_pos h]; exact sd [] [Sym.one]
  · rw [if_neg (fun e => h (shape.1 e)),if_neg h]; exact sd [] [Sym.stop]

end VHC.CertificateWords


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


namespace VHC.CheckArithmetic
open CookPvsNP

private def delay : CookSequential.Transducer Sym (Option Sym) :=
  ⟨none,fun _ x => some x,fun q _ => q⟩

theorem dropLast_poly : PolyTimeComputable (fun w : List Sym => w.dropLast) := by
  have aux (x : Sym) (w : List Sym) : CookSequential.output delay (some x) w=(x::w).dropLast := by
    induction w generalizing x with
    | nil => rfl
    | cons y ys ih => simpa [CookSequential.output,delay,List.dropLast] using congrArg (List.cons x) (ih y)
  have eq : CookSequential.output delay delay.start=(fun w : List Sym => w.dropLast) := by
    funext w; cases w with | nil => rfl | cons x xs => exact aux x xs
  rw [← eq]; exact CookSequential.polytime delay Sym.one

theorem join_lists {α : Type} [Code α] (x y : List α) :
    (Code.code x).dropLast ++ Code.code y = Code.code (x++y) := by simp [Code.code,List.append_assoc]

theorem add_nat (x y : ℕ) : (Code.code x).dropLast ++ Code.code y=Code.code (x+y) := by
  simp only [Code.code,List.dropLast_concat,List.replicate_add,List.append_assoc]

inductive Reg where | input | first | tmp | result
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {input,first,tmp,result}
  complete := by intro j; cases j <;> simp
private def st (s a : List Sym) : Reg → List Sym
  | .input => s | .first => a | _ => []
private def answer (h : Reg → Option Sym) (j : Reg) : StackAct Sym :=
  if j=result then .push (if h first=some .stop then .one else .stop) else .keep
private def leMachine : StackProg Reg Sym := .seq (CutField.cut input tmp first .stop)
  (.seq (UnaryCompare.sync first input) (.act answer))

theorem le_poly : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ, f (Code.code x)=[if x.1≤x.2 then Sym.one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × ℕ, w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes input result (by decide) leMachine _ 25 1
  rintro ⟨a,b⟩
  let w := Code.code (a,b)
  let ini := st w []
  let ds := List.replicate a Sym.one
  have cut := CutField.cut_at input tmp first (by decide) (by decide) (by decide) ini .stop ds (by simp [ds]) (Code.code b)
    (by change (ds++[Sym.stop])++Code.code b=_; simp) rfl
  let mid := st (Code.code b) (Code.code a)
  have e : Function.update (Function.update ini input (Code.code b)) first (ds ++ .stop :: ini first)=mid := by funext j; cases j <;> rfl
  rw [e] at cut
  have ei : ini=fun j => if j=input then Code.code (a,b) else [] := by funext j; cases j <;> rfl
  rw [ei] at cut
  let base := st [] []
  have sy := UnaryCompare.sync_exec first input (by decide) base a b [] []
  have es : UnaryCompare.fields first input base (UnaryCompare.digits a []) (UnaryCompare.digits b [])=mid := by
    funext j; cases j <;> rfl
  rw [es] at sy
  let dst := UnaryCompare.fields first input base (UnaryCompare.digits (a-b) []) (UnaryCompare.digits (b-a) [])
  have f := StackProg.Exec.act answer dst
  refine ⟨_,_,StackProg.Exec.seq cut (.seq sy f),?_,?_⟩
  · change [if (UnaryCompare.digits (a-b) []).head?=some Sym.stop then Sym.one else .stop] =
        [if a≤b then .one else .stop]
    by_cases h : a≤b
    · simp [h,Nat.sub_eq_zero_of_le h,UnaryCompare.digits]
    · obtain ⟨u,eq⟩ : ∃ u, a-b=u+1 := ⟨a-b-1,by omega⟩
      simp [eq,UnaryCompare.digits,List.replicate_succ,h]
  · have sm := min_le_left a b
    change 6*ds.length+8+1+(3*min a b+1+1+1) ≤ 25*((Code.code a++Code.code b).length+1)^1
    simp [ds,Code.code] <;> omega
end VHC.CheckArithmetic


namespace VHC.CheckCircuit
open CookPvsNP
variable {B δ : Type} [Fintype B] {enc : δ → List B}

/-- A polynomial-time word computation specified on a family of inputs.
Unspecified words still have a polynomial running time. -/
def Word (enc : δ → List B) (value : δ → List Sym) :=
  ∃ f : List B → List Sym, PolyTimeComputable f ∧ ∀ x, f (enc x)=value x
abbrev Typed {α : Type} [Code α] (enc : δ → List B) (value : δ → α) := Word enc (fun x => Code.code (value x))
def bit (x : Bool) : List Sym := [if x then .one else .stop]
abbrev Flag (enc : δ → List B) (value : δ → Bool) := Word enc (fun x => bit (value x))

theorem map {f : δ → List Sym} (h : Word enc f) (g : List Sym → List Sym) (hg : PolyTimeComputable g) :
    Word enc (fun x => g (f x)) := by
  obtain ⟨u,hu,spec⟩ := h
  exact ⟨g ∘ u,polyTimeComputable_comp _ _ hu hg,fun x => by simp [spec]⟩

theorem append {f g : δ → List Sym} (a : Word enc f) (b : Word enc g) : Word enc (fun x => f x++g x) := by
  obtain ⟨u,hu,su⟩ := a; obtain ⟨v,hv,sv⟩ := b
  exact ⟨_,EncodedPair.append u v hu hv,fun x => by simp [su,sv]⟩

theorem pair {α γ : Type} [Code α] [Code γ] {f : δ → α} {g : δ → γ}
    (a : Typed enc f) (b : Typed enc g) : Typed enc (fun x => (f x,g x)) := append a b

theorem applyCode {α : Type} [Code α] {f : δ → α} (a : Typed enc f) {out : α → List Sym}
    (h : ∃ g : List Sym → List Sym, PolyTimeComputable g ∧ ∀ y, g (Code.code y)=out y) :
    Word enc (fun x => out (f x)) := by
  obtain ⟨g,hg,sy⟩ := h
  simpa only [sy] using map a g hg

theorem fst {α γ : Type} [Code α] [Code γ] [CodeScan.HasReader α] {f : δ → α × γ}
    (a : Typed enc f) : Typed enc (fun x => (f x).1) := by
  obtain ⟨g,hg,sy⟩ := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) true
  apply applyCode (out := fun x => Code.code x.1) a; exact ⟨g,hg,fun ⟨x,y⟩ => sy x (Code.code y)⟩

theorem snd {α γ : Type} [Code α] [Code γ] [CodeScan.HasReader α] {f : δ → α × γ}
    (a : Typed enc f) : Typed enc (fun x => (f x).2) := by
  obtain ⟨g,hg,sy⟩ := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) false
  apply applyCode (out := fun x => Code.code x.2) a; exact ⟨g,hg,fun ⟨x,y⟩ => sy x (Code.code y)⟩

theorem le {f g : δ → ℕ} (a : Typed enc f) (b : Typed enc g) : Flag enc (fun x => decide (f x≤g x)) := by
  obtain ⟨u,hu,sy,_⟩ := CheckArithmetic.le_poly
  apply applyCode (out := fun x => bit (decide (x.1≤x.2))) (pair a b)
  exact ⟨u,hu,fun x => by simpa [bit] using sy x⟩

theorem join {α : Type} [Code α] {f g : δ → List α} (a : Typed enc f) (b : Typed enc g) :
    Typed enc (fun x => f x++g x) := by
  simpa only [CheckArithmetic.join_lists] using append (map a _ CheckArithmetic.dropLast_poly) b

theorem plus {f g : δ → ℕ} (a : Typed enc f) (b : Typed enc g) : Typed enc (fun x => f x+g x) := by
  simpa only [CheckArithmetic.add_nat] using append (map a _ CheckArithmetic.dropLast_poly) b

private def allOnes : DFA Sym Bool where
  start := true
  step := fun q a => q && decide (a=Sym.one)
  accept := {true}
private def flip : CookSequential.Transducer Sym Unit :=
  ⟨(),fun _ _ => (),fun _ a => some (if a=Sym.one then Sym.stop else .one)⟩

theorem neg {f : δ → Bool} (a : Flag enc f) : Flag enc (fun x => !(f x)) := by
  have h := map a _ (CookSequential.polytime flip Sym.one)
  have eq (b : Bool) : CookSequential.output flip () (bit b)=bit (!b) := by cases b <;> rfl
  simpa only [show flip.start=() from rfl,eq] using h

theorem both {f g : δ → Bool} (a : Flag enc f) (b : Flag enc g) : Flag enc (fun x => f x && g x) := by
  obtain ⟨u,hu,sy⟩ := CookSequential.classify_polytime allOnes Sym.one Sym.stop
  have h := map (append a b) u hu
  have eq (x y : Bool) : u (bit x++bit y)=bit (x && y) := by
    rw [sy]; cases x <;> cases y <;> simp [bit,allOnes,DFA.mem_accepts,DFA.eval,DFA.evalFrom]
  simpa only [eq] using h

theorem any {f g : δ → Bool} (a : Flag enc f) (b : Flag enc g) : Flag enc (fun x => f x || g x) := by
  simpa only [Bool.not_and,Bool.not_not] using neg (both (neg a) (neg b))

open Classical in
theorem valid {α : Type} [Code α] [CodeScan.HasReader α] {f : δ → List Sym} (a : Word enc f) :
    Flag enc (fun x => decide (∃ y : α, f x=Code.code y)) := by
  classical
  let r := CodeScan.HasReader.reader (α := α)
  obtain ⟨u,hu,sy⟩ := CookSequential.classify_polytime (CodeScan.dfa r) Sym.one Sym.stop
  have h := map a u hu
  have eq (s : List Sym) : u s=bit (decide (∃ y : α, s=Code.code y)) := by
    rw [sy,← CodeScan.dfa_codes]
    change [if ∃ y : α, Code.code y=s then Sym.one else .stop]=_
    by_cases e : ∃ y : α, s=Code.code y <;> simp [bit,e,show (∃ y : α, Code.code y=s) ↔ (∃ y : α, s=Code.code y) by simp only [eq_comm]]
  simpa only [eq] using h

end VHC.CheckCircuit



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


namespace VHC.CheckCircuit
open CookPvsNP
variable {B δ α : Type} [Fintype B] [Code α] [CodeScan.HasReader α] {enc : δ → List B}

def readOr (r : Parse.Parser α) (fallback : α) (s : List Sym) := (Parse.decode r s).getD fallback

open Classical in
theorem read (r : Parse.Parser α) (fallback : α) {g : δ → List Sym} (h : Word enc g) :
    Typed enc (fun x => readOr r fallback (g x)) := by
  classical
  let z := Code.code fallback
  have work := map (append (valid (α := α) h) h) (EncodedPair.selectWord z) (EncodedPair.select_polytime z)
  have eq (s : List Sym) : EncodedPair.selectWord z (bit (decide (∃ y : α, s=Code.code y))++s)=
      Code.code (readOr r fallback s) := by
    cases e : Parse.decode r s with
    | none =>
      have no : ¬∃ y : α, s=Code.code y := by
        rintro ⟨y,eq⟩; have pe := (Parse.decode_spec r s y).2 eq; rw [e] at pe; contradiction
      simp [bit,no,EncodedPair.selectWord,readOr,e,z]
    | some y =>
      have eq := (Parse.decode_spec r s y).1 e
      have yes : ∃ y : α, s=Code.code y := ⟨y,eq⟩
      simpa [bit,yes,EncodedPair.selectWord,readOr,e] using eq
  simpa only [eq] using work

def lastYes : DFA Sym Bool where
  start := false
  step := fun _ a => decide (a=Sym.one)
  accept := {true}

theorem mem_P {L : Lang B} {b : List B → Bool} (h : Flag id b) (spec : ∀ s, b s ↔ s∈L) :
    L∈P B := by
  obtain ⟨f,hf,hw⟩ := h
  apply mem_P_of_polyReducible L lastYes.accepts _ (CookScan.dfa_in_P lastYes)
  refine ⟨f,hf,?_⟩
  intro s
  rw [← spec,← show id s=s from rfl,hw]
  change b s = true ↔ bit (b s) ∈ lastYes.accepts
  cases b s <;> simp [bit,lastYes,DFA.mem_accepts,DFA.eval,DFA.evalFrom]

end VHC.CheckCircuit


namespace VHC.UnaryPair
open CookPvsNP
inductive Reg where | input | width | out | tmp
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {input,width,out,tmp}
  complete := by intro j; cases j <;> simp
private def state (n i s : ℕ) : Reg → List Sym
  | .input => Code.code n
  | .width => List.replicate i .one
  | .out => Code.code s
  | .tmp => []
private def advance (_ : Reg → Option Sym) : Reg → StackAct Sym
  | .input => .pop | .width | .out => .push .one | .tmp => .keep
private def copyWidth : StackProg Reg Sym := copyProg width out tmp
private def body : StackProg Reg Sym := .seq copyWidth (.seq copyWidth (.act advance))
private def more (h : Reg → Option Sym) := decide (h input=some .one)
private def squareLoop := StackProg.loop more body

private theorem copyWidth_run (n i s : ℕ) :
    copyWidth.Exec (state n i s) (state n i (i+s)) (6*i+3) := by
  have h := stack_copy width out tmp (by decide) (by decide) (by decide) (state n i s) rfl
  have eq : Function.update (state n i s) out (state n i s width ++ state n i s out) = state n i (i+s) := by
    funext j; cases j <;> first | rfl | change List.replicate i Sym.one ++ Code.code s = Code.code (i+s); simp only [Code.code,List.replicate_add,List.append_assoc]
  rw [eq] at h
  simpa only [copyWidth,state,List.length_replicate] using h

private theorem run (n i s : ℕ) : ∃ t k,
    squareLoop.Exec (state n i s) t k ∧ t out=Code.code (s+2*i*n+n*n) ∧
    k ≤ n*(12*(n+i)+13)+1 := by
  induction n generalizing i s with
  | zero => exact ⟨_,1,.loopFalse (by rfl),by simp [state],by simp⟩
  | succ n ih =>
    have a : (StackProg.act advance).Exec (state (n+1) i (i+(i+s))) (state n (i+1) ((i+(i+s))+1)) 1 := by
      convert StackProg.Exec.act advance (state (n+1) i (i+(i+s))) using 1
      funext j; cases j <;> simp [StackProg.applyAct,advance,state,StackAct.apply,Code.code,List.replicate_succ]
    obtain ⟨t,k,h,endEq,hk⟩ := ih (i+1) (i+(i+s)+1)
    have step := StackProg.Exec.seq (copyWidth_run (n+1) i s) (.seq (copyWidth_run (n+1) i (i+s)) a)
    have rr := StackProg.Exec.loopTrue (test := more) (p := body)
      (s := state (n+1) i s) (by simp [more,state,Code.code,List.replicate_succ]) step h
    refine ⟨_,_,rr,endEq.trans (congrArg Code.code (by ring)),?_⟩
    nlinarith

theorem square_poly : EncodedPair.Computes (fun n : ℕ => Code.code (n*n)) := by
  let prog : StackProg Reg Sym := .seq (pushProg out .stop) squareLoop
  apply StackGuard.compile_codes input out (by decide) prog _ 30 2
  intro n
  let ini := fun j : Reg => if j=input then Code.code n else []
  have p := (stack_basic_macros out ini).1 Sym.stop
  have eq : Function.update ini out (Sym.stop :: ini out)=state n 0 0 := by funext j; cases j <;> rfl
  rw [eq] at p
  obtain ⟨t,k,h,ee,hk⟩ := run n 0 0
  refine ⟨_,_,StackProg.Exec.seq p h,by simpa using ee,?_⟩
  simp only [Code.code,List.length_append,List.length_replicate,List.length_singleton] at *
  nlinarith

open CheckCircuit
variable {B δ : Type} [Fintype B] {enc : δ → List B}

theorem square {a : δ → ℕ} (ha : Typed enc a) : Typed enc (fun x => a x*a x) := by
  obtain ⟨f,hf,sy,_⟩ := square_poly
  exact applyCode (out := fun n : ℕ => Code.code (n*n)) ha ⟨f,hf,sy⟩

theorem chooseWord {c : δ → Bool} {f g : δ → List Sym} (hc : Flag enc c)
    (hf : Word enc f) (hg : Word enc g) : Word enc (fun x => if c x then f x else g x) := by
  have left := CheckCircuit.map (append hc hf) _ (EncodedPair.select_polytime [])
  have right := CheckCircuit.map (append (neg hc) hg) _ (EncodedPair.select_polytime [])
  convert append left right using 2 with x
  cases h : c x <;> simp [h,bit,EncodedPair.selectWord]

/-- Mathlib's square pairing, evaluated directly on unary vertex indices. -/
theorem pairNat {a b : δ → ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Typed enc (fun x => Nat.pair (a x) (b x)) := by
  have h := chooseWord (le hb ha) (plus (plus (square ha) ha) hb) (plus (square hb) ha)
  convert h using 2 with x
  by_cases lt : a x<b x
  · simp [Nat.pair,lt,Nat.not_le_of_lt lt]
  · simp [Nat.pair,lt,Nat.le_of_not_gt lt]

end VHC.UnaryPair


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


namespace VHC.CookSubroutine
open Classical
open CookPvsNP
variable {Γ : Type} [DecidableEq Γ] (M : TM Γ)
abbrev Key (M : TM Γ) := (M.Q × Option Γ) ⊕ (Bool × Option Γ)
private def bit (a b : Option Γ) : Sym := if a=b then .one else .stop
private def tape (xs : List (Option Γ)) (a : Option Γ) := xs.map (bit a)
def store (c : Cfg Γ M.Q) : Key M → List Sym
  | .inl q => if q=(c.state,c.head) then [.one] else []
  | .inr (false,a) => tape c.left a
  | .inr (true,a) => tape c.right a

private noncomputable def marker (h : Key M → Option Sym) : M.Q × Option Γ :=
  if e : ∃ q, h (.inl q)=some .one then e.choose else (M.q₀,none)
private noncomputable def top (h : Key M → Option Sym) (side : Bool) : Option Γ :=
  if e : ∃ a, h (.inr (side,a))=some .one then e.choose else none

private theorem marker_spec (c : Cfg Γ M.Q) :
    marker M (fun j => (store M c j).head?)=(c.state,c.head) := by
  have yes : ∃ q, (store M c (.inl q)).head?=some .one := ⟨(c.state,c.head),by simp [store]⟩
  rw [marker,dif_pos yes]
  have uniq (q) (hh : (store M c (.inl q)).head? = some .one) : q=(c.state,c.head) := by
    by_contra ne
    simp only [store,if_neg ne,List.head?_nil] at hh
    cases hh
  exact uniq _ yes.choose_spec

private theorem top_spec (c : Cfg Γ M.Q) (side : Bool) :
    top M (fun j => (store M c j).head?) side=(if side then c.right else c.left).headD none := by
  have same (l : List (Option Γ)) :
      (if e : ∃ a, (tape l a).head?=some .one then e.choose else none)=l.headD none := by
    cases l with
    | nil => simp [tape]
    | cons a l =>
      have yes : ∃ b, (tape (a::l) b).head?=some .one := ⟨a,by simp [tape,bit]⟩
      rw [dif_pos yes]
      have uniq (b) (hh : (tape (a::l) b).head?=some .one) : b=a := by
        by_contra ne
        simp [tape,bit,ne] at hh
      exact uniq _ yes.choose_spec
  cases side <;> exact same _

private noncomputable def go (h : Key M → Option Sym) := let q := marker M h
  decide (q.1≠M.qaccept ∧ q.1≠M.qreject)
private def updateFlag {α : Type} [DecidableEq α] (s q next : α) : StackAct Sym :=
  if s=next then (if s=q then .keep else .push .one) else .pop
private theorem update_spec {α : Type} [DecidableEq α] (s q next : α) :
    (updateFlag s q next).apply (if s=q then [Sym.one] else []) = (if s=next then [.one] else []) := by
  unfold updateFlag
  split <;> split_ifs <;> rfl

private noncomputable def act (h : Key M → Option Sym) : Key M → StackAct Sym :=
  let q := marker M h
  let (p,a,d) := M.δ q.1 q.2
  let right := decide (d=Move.right)
  let next := (p,top M h right)
  fun j => match j with
  | .inl s => updateFlag s q next
  | .inr (side,b) => if side=right then .pop else .push (bit b a)

noncomputable def simulate : StackProg (Key M) Sym := .loop (go M) (.act (act M))

private theorem step (c : Cfg Γ M.Q) (hn : ¬ M.IsHalting c) :
    (StackProg.act (act M)).Exec (store M c) (store M (M.step c)) 1 := by
  obtain ⟨p,a,d,ed⟩ : ∃ p a d, M.δ c.state c.head=(p,a,d) := by
    rcases M.δ c.state c.head with ⟨p,a,d⟩; exact ⟨_,_,_,rfl⟩
  convert StackProg.Exec.act (act M) (store M c) using 1
  funext j
  cases d <;> rcases j with q|⟨b,x⟩
  all_goals simp only [StackProg.applyAct,act,marker_spec,ed,reduceCtorEq,decide_false,decide_true,top_spec,
    Bool.false_eq_true,if_false,if_true,TM.step,if_neg hn]
  · cases e : c.left <;> simp [store,e,update_spec,List.headD]
  · cases b <;> cases e : c.left <;> simp [store,e,tape,StackAct.apply,List.headD]
  · simp [store,update_spec]
  · cases b <;> cases e : c.right <;> simp [store,e,tape,StackAct.apply,List.headD]

private theorem halt_test (c : Cfg Γ M.Q) (hc : M.IsHalting c) :
    go M (fun j => (store M c j).head?)=false := by
  rcases hc with h|h <;> simp [go,marker_spec,h]

theorem simulate_run (n : ℕ) (c : Cfg Γ M.Q) (halt : M.IsHalting (M.run n c)) :
    ∃ k≤3*n+1, (simulate M).Exec (store M c) (store M (M.run n c)) k := by
  induction n generalizing c with
  | zero =>
    exact ⟨1,by simp,.loopFalse (halt_test M c halt)⟩
  | succ n ih =>
    by_cases hc : M.IsHalting c
    · have fixed : M.run (n+1) c=c := Function.iterate_fixed (by simp [TM.step,hc]) _
      rw [fixed]
      exact ⟨1,by omega,.loopFalse (halt_test M c hc)⟩
    · have eq : M.run (n+1) c=M.run n (M.step c) := Function.iterate_succ_apply .. 
      rw [eq] at halt ⊢
      obtain ⟨k,hk,r⟩ := ih (M.step c) halt
      exact ⟨_,by omega,.loopTrue (by simpa [go,marker_spec,TM.IsHalting,not_or] using hc) (step M c hc) r⟩

abbrev Bank (M : TM Γ) := Bool ⊕ Key M
abbrev input : Bank M := .inl false
abbrev temp : Bank M := .inl true
private def loaded (xs : List Sym) (ys : List (Option Γ)) : Bank M → List Sym
  | .inl false => []
  | .inl true => xs
  | .inr (.inr (true,a)) => tape ys a
  | _ => []

private def loadAct (ι : Sym → Γ) (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inl true => .pop
  | .inr (.inr (true,a)) => .push (bit a ((h (temp M)).map ι))
  | _ => .keep
private def loadTest (h : Bank M → Option Sym) := (h (temp M)).isSome
private def load (ι : Sym → Γ) := StackProg.loop (loadTest M) (.act (loadAct M ι))

private theorem load_run (ι : Sym → Γ) (w : List Sym) (ys : List (Option Γ)) :
    (load M ι).Exec (loaded M w ys) (loaded M [] (w.reverse.map (some ∘ ι) ++ ys)) (3*w.length+1) := by
  induction w generalizing ys with
  | nil => exact .loopFalse (by rfl)
  | cons a w ih =>
    have st : (StackProg.act (loadAct M ι)).Exec (loaded M (a::w) ys) (loaded M w (some (ι a)::ys)) 1 := by
      convert StackProg.Exec.act (loadAct M ι) (loaded M (a::w) ys) using 1
      funext j; rcases j with b|(_|⟨b,x⟩) <;> first | cases b <;> rfl | rfl
    have h := StackProg.Exec.loopTrue (test := loadTest M) (by rfl) st (ih (some (ι a)::ys))
    simpa [load,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

private noncomputable def startAct (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inr (.inl q) => if q=(M.q₀,top M (fun j => h (.inr j)) true) then .push .one else .keep
  | .inr (.inr (true,_)) => .pop
  | _ => .keep
private def initWord (w : List Sym) (j : Bank M) := if j=input M then w else []

noncomputable def prepare (ι : Sym → Γ) : StackProg (Bank M) Sym :=
  .seq (transferProg (input M) (fun j => decide (j=temp M))) (.seq (load M ι) (.act (startAct M)))

theorem prepare_exec (ι : Sym → Γ) (w : List Sym) :
    (prepare M ι).Exec (initWord M w) (Sum.elim (fun _ => []) (store M (M.init (w.map ι)))) (6*w.length+5) := by
  have tr := stack_transfer (input M) (fun j => decide (j=temp M)) (initWord M w)
  have eq : transferStore (input M) (fun j => decide (j=temp M)) (initWord M w)=loaded M w.reverse [] := by
    funext j; rcases j with b|(_|⟨b,x⟩) <;> first | cases b <;> simp [transferStore,initWord,input,temp,loaded,tape] | rfl
  rw [eq] at tr
  let ys := w.map (some ∘ ι)
  have ld := load_run M ι w.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at ld
  let seed : Cfg Γ M.Q := ⟨M.q₀,[],none,ys⟩
  have same : top M (fun j => (loaded M [] ys (.inr j)).head?) true = ys.headD none := by
    have h := top_spec M seed true
    unfold top
    change (if e : ∃ a, (tape ys a).head?=some .one then e.choose else none)=_
    exact h
  have go : (StackProg.act (startAct M)).Exec (loaded M [] ys)
      (Sum.elim (fun _ => []) (store M (M.init (w.map ι)))) 1 := by
    convert StackProg.Exec.act (startAct M) (loaded M [] ys) using 1
    funext j
    rcases j with b|q|⟨b,x⟩
    · cases b <;> rfl
    · change (if q=(M.q₀,((w.map ι).map some).headD none) then [Sym.one] else []) =
        (if q=(M.q₀,top M (fun j => (loaded M [] ys (.inr j)).head?) true) then StackAct.push .one else .keep).apply []
      rw [same,List.map_map]
      change (if q=(M.q₀,ys.headD none) then _ else _) = _
      split <;> rfl
    · cases b <;> simp [store,TM.init,List.map_map,StackProg.applyAct,startAct,loaded,tape,ys,StackAct.apply]
  have result := StackProg.Exec.seq tr (.seq ld go)
  have ck : (initWord M w (input M)).length=w.length := by simp [initWord]
  rw [ck] at result
  rw [show 6*w.length+5=3*w.length+1+1+(3*w.length+1+1+1) by omega]
  exact result

private noncomputable def decode (ι : Sym ↪ Γ) (a : Option Γ) : Option Sym :=
  if h : ∃ s, some (ι s)=a then some h.choose else none

private theorem decode_some (ι : Sym ↪ Γ) (s : Sym) : decode ι (some (ι s))=some s := by
  have h : ∃ y, some (ι y)=some (ι s) := ⟨s,rfl⟩
  rw [decode,dif_pos h]
  exact congrArg some (ι.injective (Option.some.inj h.choose_spec))

private def drainStore (c : Cfg Γ M.Q) (ys : List (Option Γ)) (acc : List Sym) : Bank M → List Sym :=
  Sum.elim (fun b => if b then acc else []) (store M {c with right := ys})

private noncomputable def insertHead (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inr (.inr (true,b)) => .push (bit b (marker M (fun j => h (.inr j))).2)
  | _ => .keep

private noncomputable def drainAct (ι : Sym ↪ Γ) (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inl true => match decode ι (top M (fun j => h (.inr j)) true) with
    | none => .keep | some a => .push a
  | .inr (.inr (true,_)) => .pop
  | _ => .keep

private def hasCell (h : Bank M → Option Sym) := (h (.inr (.inr (true,none)))).isSome
private noncomputable def drain (ι : Sym ↪ Γ) := StackProg.loop (hasCell M) (.act (drainAct M ι))

private theorem drain_run (ι : Sym ↪ Γ) (c : Cfg Γ M.Q) (ys : List (Option Γ)) (acc : List Sym) :
    (drain M ι).Exec (drainStore M c ys acc) (drainStore M c [] ((ys.filterMap (decode ι)).reverse++acc))
      (3*ys.length+1) := by
  induction ys generalizing acc with
  | nil => exact .loopFalse (by rfl)
  | cons a ys ih =>
    let acc' := ((decode ι a).toList.reverse ++ acc)
    have readTop : top M (fun j => (drainStore M c (a::ys) acc (.inr j)).head?) true=a :=
      top_spec M {c with right := a::ys} true
    have st : (StackProg.act (drainAct M ι)).Exec (drainStore M c (a::ys) acc) (drainStore M c ys acc') 1 := by
      convert StackProg.Exec.act (drainAct M ι) (drainStore M c (a::ys) acc) using 1
      funext j; rcases j with b|q|⟨b,x⟩
      · cases b
        · rfl
        · change acc'=(match decode ι (top M (fun j => (drainStore M c (a::ys) acc (.inr j)).head?) true) with
                       | none => StackAct.keep | some a => .push a).apply acc
          rw [readTop]; cases e : decode ι a <;> simp [acc',e,StackAct.apply]
      · rfl
      · cases b <;> rfl
    have run := StackProg.Exec.loopTrue (test := hasCell M) (by rfl) st (ih acc')
    cases e : decode ι a <;> simpa [drain,acc',List.filterMap_cons,e,List.reverse_cons,List.append_assoc,
      Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

noncomputable def collect (ι : Sym ↪ Γ) : StackProg (Bank M) Sym :=
  .seq (.act (insertHead M)) (.seq (drain M ι) (transferProg (temp M) (fun j => decide (j=input M))))

private theorem trim_decode (ι : Sym ↪ Γ) (ys : List (Option Γ)) :
    (ys.dropWhile Option.isNone).filterMap (decode ι)=ys.filterMap (decode ι) := by
  induction ys with
  | nil => rfl
  | cons a ys ih => cases a <;> simp [List.dropWhile,decode,List.filterMap_cons,ih]

theorem collect_exec (ι : Sym ↪ Γ) (c : Cfg Γ M.Q) (v : List Sym)
    (eq : M.output c=v.map (some ∘ ι)) : ∃ t k,
    (collect M ι).Exec (Sum.elim (fun _ => []) (store M c)) t k ∧ t (input M)=v ∧ k≤6*c.right.length+11 := by
  let ys := c.head::c.right
  have initial : (StackProg.act (insertHead M)).Exec (Sum.elim (fun _ => []) (store M c))
      (drainStore M c ys []) 1 := by
    convert StackProg.Exec.act (insertHead M) (Sum.elim (fun _ => []) (store M c)) using 1
    funext j; rcases j with b|q|⟨b,x⟩
    · cases b <;> rfl
    · rfl
    · cases b
      · rfl
      · change bit x c.head :: _ = bit x (marker M (fun j => (store M c j).head?)).2 :: _
        rw [marker_spec] <;> rfl
  have rr := drain_run M ι c ys []
  simp only [List.append_nil] at rr
  have out : ys.filterMap (decode ι)=v := by
    have h := congrArg (List.filterMap (decode ι)) eq
    simp only [TM.output,List.filterMap_reverse,trim_decode,List.reverse_reverse] at h
    have keep : ∀ w : List Sym, (w.map (some ∘ ι)).filterMap (decode ι)=w := by
      intro w; induction w with | nil => rfl | cons a w ih => simp [decode_some,ih,List.filterMap_cons]
    exact h.trans (keep v)
  rw [out] at rr
  let post := drainStore M c [] v.reverse
  have tr := stack_transfer (temp M) (fun j => decide (j=input M)) post
  refine ⟨_,_,StackProg.Exec.seq initial (.seq rr tr),?_,?_⟩
  · simp [transferStore,post,temp,input,drainStore]
  · have len := List.length_filterMap_le (f := decode ι) (l := ys)
    rw [out] at len
    change 1+1+(3*ys.length+1+1+(3*v.reverse.length+1))≤_
    simp only [List.length_reverse,ys,List.length_cons] at * <;> omega

/-- Any polynomial-time Cook word map can be called as a clocked stack
subroutine between loop iterations, with all work registers reset. -/
theorem of_polytime {f : List Sym → List Sym} (hf : PolyTimeComputable f) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (i : K) (p : StackProg K Sym) (C d : ℕ),
    ∀ w : List Sym, ∃ n≤C*(w.length+1)^d,
      p.Exec (StackReset.saved i w) (StackReset.saved i (f w)) n := by
  classical
  obtain ⟨Γ',fin,ii,io,T,k,h⟩ := hf
  let i := input T
  let stage := (prepare T ii).seq (StackFrame.right (simulate T))
  let prog := stage.seq (collect T io)
  refine ⟨Bank T,inferInstance,inferInstance,i,prog.seq (StackReset.reset i),1000*(k+1),max k 1,?_⟩
  intro w
  let n := w.length^k+k
  let c := T.run n (T.init (w.map ii))
  obtain ⟨halt,word⟩ := h w
  obtain ⟨u,hu,sim⟩ := simulate_run T n (T.init (w.map ii)) halt
  have pre := prepare_exec T ii w
  have r := StackProg.Exec.seq pre (StackFrame.right_exec (fun _ : Bool => ([] : List Sym)) sim)
  change stage.Exec (StackReset.saved i w) (Sum.elim (fun _ => []) (store T c)) (6*w.length+5+1+u) at r
  have size := StackReset.stack_length r (Sum.inr (Sum.inr (true,(none : Option Γ'))))
  change (tape c.right none).length≤0+(6*w.length+5+1+u) at size
  simp only [tape,List.length_map] at size
  obtain ⟨t,v,finRun,spec,hv⟩ := collect_exec T io c (f w) word
  have joined := StackProg.Exec.seq r finRun
  obtain ⟨m,hm,reset⟩ := StackReset.exec_then_reset i joined 0
    (fun j hj => by simp [StackReset.saved,hj])
  rw [spec] at reset
  refine ⟨m,?_,reset⟩
  let N := (w.length+1)^(max k 1)
  have a : w.length^k≤N := (Nat.pow_le_pow_left (by omega : w.length≤w.length+1) k).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have b : w.length+1≤N := by
    calc
      w.length+1 = (w.length+1)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have pos : 1≤N := by omega
  have kN := Nat.mul_le_mul_left k pos
  change u ≤ 3*(w.length^k+k)+1 at hu
  change m≤1000*(k+1)*N
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  simp only [Nat.mul_one] at kN
  omega
end VHC.CookSubroutine


namespace VHC.ListPrimitives
open CookPvsNP CheckCircuit
theorem const_poly (v : List Sym) : PolyTimeComputable (fun _ : List Sym => v) := by
  apply stack_program_polytime (YoungControl.SupportCode.pushWord true v) false true _ (2*v.length+1)
  intro w
  let start := fun j : Bool => if j=false then w else []
  have run := YoungControl.SupportCode.prefix_exec true v start
  refine ⟨_,_,by omega,run,?_⟩
  simp [start]

theorem id_poly : PolyTimeComputable (id : List Sym → List Sym) := by
  apply stack_program_polytime (.act (fun _ _ => .keep) : StackProg Bool Sym) false false _ 1
  intro w
  refine ⟨_,1,by omega,.act _ _,?_⟩
  rfl

private def withFlag (s : List Sym) (s' : List Sym) : Bool → List Sym
  | false => s | true => s'
private def countAct (_ : Bool → Option Sym) (b : Bool) : StackAct Sym := if b then .push .one else .pop
private def countLoop := StackProg.loop (fun h : Bool → Option Sym => (h false).isSome) (.act countAct)
private theorem count_run (w : List Sym) (n : ℕ) : countLoop.Exec
    (withFlag w (Code.code n)) (withFlag [] (Code.code (w.length+n))) (3*w.length+1) := by
  induction w generalizing n with
  | nil => simpa [countLoop] using (StackProg.Exec.loopFalse (p := .act countAct) (s := withFlag [] (Code.code n))
      (test := fun h : Bool → Option Sym => (h false).isSome) (by rfl))
  | cons a w ih =>
    have step : (StackProg.act countAct).Exec (withFlag (a::w) (Code.code n)) (withFlag w (Code.code (n+1))) 1 := by
      convert StackProg.Exec.act countAct (withFlag (a::w) (Code.code n)) using 1
      funext j; cases j <;> simp [withFlag,StackProg.applyAct,countAct,StackAct.apply,Code.code,List.replicate_succ]
    have run := StackProg.Exec.loopTrue (test := fun h : Bool → Option Sym => (h false).isSome) (by rfl) step (ih (n+1))
    simpa [countLoop,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

theorem size_poly : PolyTimeComputable (fun w : List Sym => Code.code w.length) := by
  obtain ⟨d,hd⟩ := polynomial_absorb 4 1 4
  apply stack_program_polytime (.seq (pushProg true .stop) countLoop) false true _ d
  intro w
  let start := fun j : Bool => if j=false then w else []
  have push := (stack_basic_macros true start).1 Sym.stop
  have eq : Function.update start true (Sym.stop :: start true)=withFlag w (Code.code 0) := by funext j; cases j <;> rfl
  rw [eq] at push
  refine ⟨_,_,le_trans ?_ (hd w.length),.seq push (count_run w 0),?_⟩
  · simp only [pow_one] <;> omega
  · simp [withFlag]

private def drop := CookSequential.Transducer.mk (A := Sym) false (fun _ _ => true) (fun seen a => if seen then some a else none)
theorem tail_poly : PolyTimeComputable (fun w : List Sym => w.tail) := by
  have keep (w : List Sym) : CookSequential.output drop true w=w := by
    induction w with | nil => rfl | cons a w ih => simpa [drop,CookSequential.output] using ih
  have eq : CookSequential.output drop drop.start = (fun w : List Sym => w.tail) := by
    funext w; cases w with | nil => rfl | cons a w => exact keep w
  rw [←eq]; exact CookSequential.polytime drop .one

private def consDFA : DFA Sym (Option Bool) where
  start := none
  step q s := some (q.getD (decide (s=Sym.cons)))
  accept := {some true}

private theorem cons_check : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    ∀ w, f w=bit (decide (w.head?=some .cons)) := by
  classical
  obtain ⟨f,hf,spec⟩ := CookSequential.classify_polytime consDFA .one .stop
  have rest (w : List Sym) (b : Bool) : consDFA.evalFrom (some b) w=some b := by
    induction w with | nil => rfl | cons a w ih => exact ih
  refine ⟨f,hf,fun w => ?_⟩
  rw [spec]; cases w with
  | nil => simp [bit,consDFA,DFA.mem_accepts,DFA.eval,DFA.evalFrom]
  | cons a w =>
    change [if consDFA.evalFrom (some (decide (a=Sym.cons))) w ∈ consDFA.accept then _ else _]=_
    rw [rest]; cases a <;> simp [consDFA,bit]


variable {B δ α : Type} [Fintype B] [Code α] {enc : δ → List B}
theorem constOn {f : δ → List Sym} (h : Word enc f) (s : List Sym) : Word enc (fun _ => s) :=
  CheckCircuit.map h _ (const_poly _)
theorem nonempty {l : δ → List α} (hl : Typed enc l) : Flag enc (fun x => !(l x).isEmpty) := by
  obtain ⟨f,hf,h⟩ := cons_check
  apply applyCode (out := fun l : List α => bit (!l.isEmpty)) hl
  refine ⟨f,hf,fun l => ?_⟩; rw [h]; cases l <;> rfl

theorem split [CodeScan.HasReader α] {l : δ → List α} (hl : Typed enc l) (fallback : α) :
    Typed enc (fun x => (l x).headD fallback) ∧ Typed enc (fun x => (l x).tail) := by
  have non := nonempty hl
  have raw := CheckCircuit.map hl _ tail_poly
  have part (b : Bool) := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) b
  obtain ⟨f,hf,first⟩ := part true
  obtain ⟨g,hg,rest⟩ := part false
  have h := UnaryPair.chooseWord non (CheckCircuit.map raw f hf) (constOn hl (Code.code fallback))
  have t := UnaryPair.chooseWord non (CheckCircuit.map raw g hg) (constOn hl (Code.code ([] : List α)))
  constructor
  · convert h using 2 with x
    dsimp only
    cases e : l x with
    | nil => rfl
    | cons a xs =>
      simpa [Code.code,List.append_assoc] using (first a (Code.code xs)).symm
  · convert t using 2 with x
    dsimp only
    cases e : l x with
    | nil => rfl
    | cons a xs =>
      simpa [Code.code,List.append_assoc] using (rest a (Code.code xs)).symm
end VHC.ListPrimitives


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


namespace VHC.BoundedIteration
open CookPvsNP
inductive Outer where | count | out | tmp
  deriving DecidableEq
instance : Fintype Outer where
  elems := {.count,.out,.tmp}
  complete := by intro j; cases j <;> simp
variable {K : Type} [DecidableEq K] (i : K) (p : StackProg K Sym)
private abbrev R (K : Type) := Outer ⊕ K
private abbrev counter : R K := .inl .count
private abbrev raw : R K := .inr i
private abbrev result : R K := .inl .out
private abbrev scratch : R K := .inl .tmp
private def bank (n : ℕ) (j : Outer) := if j=.count then Code.code n else []
private def st (n : ℕ) (s : List Sym) : R K → List Sym := Sum.elim (bank n) (StackReset.saved i s)
private def one := StackProg.seq (popProg (counter : R K)) (StackFrame.right p)
private def more (h : R K → Option Sym) := decide (h counter=some .one)
private def loop := StackProg.loop more (one p)

private theorem loop_exec {f : List Sym → List Sym} {C d : ℕ}
    (run : ∀ w : List Sym, ∃ u≤C*(w.length+1)^d, p.Exec (StackReset.saved i w) (StackReset.saved i (f w)) u)
    (n : ℕ) (s : List Sym) (B : ℕ) (bounded : ∀ j≤n, (f^[j] s).length+1≤B) :
    ∃ k≤n*(C*B^d+4)+1, (loop p).Exec (st i n s) (st i 0 (f^[n] s)) k := by
  induction n generalizing s with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    have pop := (stack_basic_macros (counter : R K) (st i (n+1) s)).2.1
    have eq : Function.update (st i (n+1) s) counter ((st i (n+1) s) counter).tail=st i n s := by
      funext j; rcases j with j|j; · cases j <;> rfl
      rfl
    rw [eq] at pop
    obtain ⟨u,hu,h⟩ := run s
    have row := StackProg.Exec.seq pop (StackFrame.right_exec (bank n) h)
    have later (j) (hj : j≤n) := bounded (j+1) (Nat.succ_le_succ hj)
    obtain ⟨k,hk,rest⟩ := ih (f s) (fun j hj => later j hj)
    have done := StackProg.Exec.loopTrue (test := more) (p := one p)
      (s := st i (n+1) s) (by simp [more,st,counter,bank,Code.code,List.replicate_succ]) row rest
    refine ⟨_,?_,done⟩
    have hb := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (bounded 0 (Nat.zero_le _)) d)
    change C*(s.length+1)^d≤C*B^d at hb
    rw [Nat.succ_mul] <;> omega

/-- Iterate a fixed typed update a unary number of times. The size
hypothesis bounds each intermediate code by one polynomial in the original
input. The resulting Cook transducer rejects malformed input codes. -/
theorem polytime {α : Type} [Code α] [CodeScan.HasReader α] (F : α → α)
    (update : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x, f (Code.code x)=Code.code (F x))
    (A b : ℕ) (growth : ∀ (n : ℕ) x j, j≤n →
      (Code.code (F^[j] x)).length+1 ≤ A*((Code.code (n,x)).length+1)^b) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x : ℕ × α, g (Code.code x)=Code.code (F^[x.1] x.2)) ∧
      ∀ w, (¬ ∃ x : ℕ × α, w=Code.code x) → g w=[] := by
  classical
  obtain ⟨f,hf,fu⟩ := update
  obtain ⟨K,ft,dec,i,p,C,d,call⟩ := CookSubroutine.of_polytime hf
  have sim : Function.Semiconj Code.code F f := fun x => (fu x).symm
  let init := UnaryCompare.moveField (raw i) (counter : R K)
  let finish : StackProg (R K) Sym := copyProg (raw i) result scratch
  let prog := init.seq ((loop p).seq finish)
  apply StackGuard.compile_codes (raw i) result (by simp [raw,result]) prog _ (C*A^d+6*A+20) (b*d+b+1)
  rintro ⟨n,x⟩
  let s := Code.code x
  let N := (Code.code (n,x)).length+1
  let B := A*N^b
  have bound (j) (hj : j≤n) : (f^[j] s).length+1≤B := by
    rw [show f^[j] s=Code.code (F^[j] x) from ((sim.iterate_right j) x).symm]
    exact growth n x j hj
  obtain ⟨u,hu,run⟩ := loop_exec i p call n s B bound
  have initRun := UnaryCompare.moveField_exec (raw i) counter (by simp [raw,counter]) (fun _ => []) n s []
  have iniEq : UnaryCompare.fields (raw i) counter (fun _ => []) (UnaryCompare.digits n s) [] =
      (fun j => if j=raw i then Code.code (n,x) else []) := by
    funext j; by_cases e : j=raw i
    · subst j; simp [UnaryCompare.fields,UnaryCompare.digits,Code.code,List.append_assoc,s]
    · simp [UnaryCompare.fields,e]
  have seed : UnaryCompare.fields (raw i) counter (fun _ => []) s (UnaryCompare.digits n [])=st i n s := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases e : j=i <;> simp [UnaryCompare.fields,st,StackReset.saved,raw,counter,e]
  rw [iniEq,seed] at initRun
  let last := st i 0 (f^[n] s)
  have cp := stack_copy (raw i) result scratch (by simp [raw,result]) (by simp [raw,scratch]) (by simp [result,scratch]) last rfl
  refine ⟨_,_,StackProg.Exec.seq initRun (.seq run cp),?_,?_⟩
  · change Function.update last result (last (raw i)++last result) result = _
    simp [last,st,raw,result,StackReset.saved,bank,s,← (sim.iterate_right n).eq]
  · have bn := bound n le_rfl
    have ln : n≤N := by
      change n≤(Code.code n ++ Code.code x).length+1
      simp only [Code.code,List.length_append,List.length_replicate,List.length_singleton]
      omega
    have pos : 0<N := Nat.zero_lt_succ _
    let L := N^(b*d+b+1)
    have hl (j) (hj : j≤b*d+b+1) : N^j≤L := Nat.pow_le_pow_right pos hj
    have h1 : N≤L := by simpa using hl 1 (by omega)
    have h2 := hl b (by omega)
    have h3 := hl (1+b*d) (by omega)
    have h4 : 1≤L := by simpa using hl 0 (Nat.zero_le _)
    have mul := Nat.mul_le_mul_right (C*B^d+4) ln
    have eqlast : last (raw i)=f^[n] s := by simp [last,st,raw,StackReset.saved]
    rw [eqlast]
    change 3*n+5+1+(u+1+(6*(f^[n] s).length+3))≤(C*A^d+6*A+20)*L
    dsimp only [B] at bn mul hu
    rw [Nat.mul_pow,← Nat.pow_mul] at mul hu
    have ex : N*(C*(A^d*N^(b*d))+4)=(C*A^d)*N^(1+b*d)+4*N := by rw [Nat.pow_add,Nat.pow_one]; ring
    rw [ex] at mul
    have m1 := Nat.mul_le_mul_left (C*A^d) h3
    have m2 := Nat.mul_le_mul_left A h2
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6 A L]
    omega
end VHC.BoundedIteration


namespace VHC.FlatMap
open CookPvsNP CheckCircuit
variable {α β γ : Type} [Code α] [Code β] [Code γ]
abbrev State (α β γ : Type) := α × List β × List γ
private def step (g : α → β → List γ) : State α β γ → State α β γ
  | (a,[],acc) => (a,[],acc)
  | (a,x::xs,acc) => (a,xs,acc++g a x)

private theorem spec (g : α → β → List γ) (a : α) (xs : List β) (acc : List γ) (n : ℕ) :
    (step g)^[n] (a,xs,acc) = (a,xs.drop n,acc++(xs.take n).flatMap (g a)) := by
  induction n generalizing xs acc with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply]; cases xs <;> simp [step,ih,List.append_assoc]

private def len {σ : Type} [Code σ] (x : σ) := (Code.code x).length
private theorem cons_len (x : β) (xs : List β) : len (x::xs)=1+len x+len xs := by
  simp [len,Code.code,List.append_assoc] <;> omega
private theorem append_len (xs ys : List β) : len (xs++ys)≤len xs+len ys := by
  simp [len,Code.code,List.append_assoc] <;> omega
private theorem sub_len {xs ys : List β} (h : xs.Sublist ys) : len xs≤len ys := by
  have l := (h.flatMap (fun b => Sym.cons :: Code.code b)).length_le
  change (_ ++ [_]).length ≤ (_ ++ [_]).length
  simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using l
private theorem item_len {x : β} {xs : List β} (h : x∈xs) : len x≤len xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [cons_len]; rcases List.mem_cons.mp h with rfl|h <;> first | omega | exact (ih h).trans (by omega)
private theorem count_le (xs : List β) : xs.length≤len xs := by
  induction xs with | nil => simp | cons a xs ih => rw [cons_len,List.length_cons] <;> omega
private theorem pair_len {σ τ : Type} [Code σ] [Code τ] (x : σ) (y : τ) : len (x,y)=len x+len y :=
  List.length_append
private theorem poly_bound {f : List Sym → List Sym} (hf : PolyTimeComputable f) :
    ∃ C d, ∀ w, (f w).length≤C*(w.length+1)^d := by
  obtain ⟨K,fin,de,i,p,C,d,run⟩ := CookSubroutine.of_polytime hf
  refine ⟨C+1,max d 1,?_⟩; intro w
  obtain ⟨n,hn,h⟩ := run w
  have bound := StackReset.stack_length h i
  simp [StackReset.saved] at bound
  have a := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0<w.length+1) (le_max_left d 1))
  have b := Nat.pow_le_pow_right (by omega : 0<w.length+1) (le_max_right d 1)
  rw [pow_one] at b; rw [Nat.add_mul,Nat.one_mul] <;> omega

private theorem growth (g : α → β → List γ) (C d : ℕ)
    (hg : ∀ a x, len (g a x)≤C*(len (a,x)+1)^d) :
    ∀ (n : ℕ) (s : State α β γ) (j : ℕ), j≤n →
      len ((step g)^[j] s)+1 ≤ (C+4)*(len (n,s)+1)^(d+1) := by
  rintro n ⟨a,xs,acc⟩ j _
  let N := len (n,a,xs,acc)+1
  have size : N=len n+len a+len xs+len acc+1 := by simp only [N,pair_len] <;> omega
  have flatten (l : List β) (sub : l.Sublist xs) : len (l.flatMap (g a))≤1+l.length*(C*N^d) := by
    induction l with
    | nil => simp [len,Code.code]
    | cons y ys ih =>
      have cy := item_len (sub.subset (by simp : y∈y::ys))
      have bound := hg a y
      rw [pair_len] at bound
      have mono := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show len a+len y+1≤N by omega) d)
      have tail := ih ((List.tail_sublist _).trans sub)
      have le := append_len (g a y) (ys.flatMap (g a))
      rw [List.flatMap_cons,List.length_cons,Nat.succ_mul] <;> omega
  have sub := List.take_sublist j xs
  have flat := flatten (xs.take j) sub
  have l := (sub.length_le).trans (count_le xs)
  have m := Nat.mul_le_mul_right (C*N^d) (show (xs.take j).length≤N by omega)
  have append := append_len acc ((xs.take j).flatMap (g a))
  have rest := sub_len (List.drop_sublist j xs)
  have pos : 0<N := by omega
  have base : N≤N^(d+1) := by simpa using Nat.pow_le_pow_right pos (show 1≤d+1 by omega)
  rw [spec,pair_len,pair_len]
  change _ ≤ (C+4)*N^(d+1)
  rw [Nat.add_mul]
  have mult : N*(C*N^d)=C*N^(d+1) := by rw [pow_succ]; ac_rfl
  rw [mult] at m
  omega

variable [CodeScan.HasReader α] [CodeScan.HasReader β] [CodeScan.HasReader γ] [Inhabited β]
theorem polytime (g : α → β → List γ)
    (mapper : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x : α × β, f (Code.code x)=Code.code (g x.1 x.2)) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x : α × List β,
      f (Code.code x)=Code.code (x.2.flatMap (g x.1)) := by
  obtain ⟨f,hf,hw⟩ := mapper
  let S := State α β γ
  let enc := (Code.code : S → List Sym)
  have idw : Typed enc (id : S → S) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let ctx := CheckCircuit.fst idw
  let rem := CheckCircuit.fst (CheckCircuit.snd idw)
  let acc := CheckCircuit.snd (CheckCircuit.snd idw)
  obtain ⟨hd,tl⟩ := ListPrimitives.split rem default
  have row := applyCode (out := fun x : α × β => Code.code (g x.1 x.2)) (pair ctx hd) ⟨f,hf,hw⟩
  have next := pair ctx (pair tl (join acc row))
  have gate := UnaryPair.chooseWord (ListPrimitives.nonempty rem) next idw
  have update : Typed enc (step g) := by
    convert gate using 2 with x
    rcases x with ⟨a,xs,b⟩
    cases xs <;> rfl
  obtain ⟨C,d,bound⟩ := poly_bound hf
  have rowBound (a : α) (x : β) : len (g a x)≤C*(len (a,x)+1)^d := by
    have h := bound (Code.code (a,x))
    rwa [hw] at h
  obtain ⟨iter,hiter,ei,_⟩ := BoundedIteration.polytime (step g) update _ _ (growth g C d rowBound)
  let input := (Code.code : α × List β → List Sym)
  have src : Typed input (id : α × List β → _) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let xs := CheckCircuit.snd src
  have ticks := CheckCircuit.map xs _ ListPrimitives.size_poly
  have init := pair (CheckCircuit.fst src) (pair xs (ListPrimitives.constOn src (Code.code ([] : List γ))))
  have value := applyCode (out := fun z : ℕ × S => Code.code ((step g)^[z.1] z.2)) (pair ticks init) ⟨iter,hiter,ei⟩
  have out := CheckCircuit.snd (CheckCircuit.snd value)
  obtain ⟨u,hu,su⟩ := out
  refine ⟨u,hu,?_⟩
  rintro ⟨a,l⟩
  rw [show Code.code (a,l)=input (a,l) from rfl,su]
  change Code.code (((step g)^[(Code.code l).length] (a,l,[])).2.2)=Code.code (l.flatMap (g a))
  have bound : l.length ≤ (Code.code l).length := count_le l
  simp [spec,List.take_of_length_le bound]
end VHC.FlatMap


namespace VHC.UnaryRange
open CookPvsNP CheckCircuit
private def tick (s : ℕ × List ℕ) := (s.1+1,s.2++[s.1])
private theorem spec (n i : ℕ) (acc : List ℕ) :
    tick^[n] (i,acc)=(i+n,acc++List.range' i n) := by
  induction n generalizing i acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change tick^[n] (i+1,acc++[i])=_
    rw [ih]; simp [List.range',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem listBound (xs : List ℕ) (M : ℕ) (hb : ∀ x∈xs, x≤M) :
    (Code.code xs).length ≤ xs.length*(M+2)+1 := by
  induction xs with
  | nil => simp [Code.code]
  | cons x xs ih =>
    have one := hb x (by simp)
    have tail := ih (fun t ht => hb t (by simp [ht]))
    have el : (Code.code (x::xs)).length=1+(Code.code x).length+(Code.code xs).length := by
      simp [Code.code,List.append_assoc] <;> omega
    rw [el]
    simp only [List.length_cons,List.length_append,Nat.succ_mul]
    have hx : (Code.code x).length=x+1 := by simp [Code.code]
    omega

private theorem growth (n : ℕ) (s : ℕ × List ℕ) (j : ℕ) (hj : j≤n) :
    (Code.code (tick^[j] s)).length+1 ≤ 8*((Code.code (n,s)).length+1)^2 := by
  rcases s with ⟨i,acc⟩; rw [spec]
  have rb := listBound (List.range' i j) (i+j) (fun x hx => (List.mem_range'_1.mp hx).2.le)
  simp only [List.length_range'] at rb
  have join : (Code.code (acc++List.range' i j)).length≤(Code.code acc).length+(Code.code (List.range' i j)).length := by
    simp [Code.code,List.append_assoc] <;> omega
  let N := (Code.code (n,i,acc)).length+1
  have size : N=n+i+(Code.code acc).length+3 := by
    change (Code.code n++(Code.code i++Code.code acc)).length+1=_
    simp only [List.length_append,show (Code.code n).length=n+1 by simp [Code.code],
      show (Code.code i).length=i+1 by simp [Code.code]] <;> omega
  have sq := Nat.mul_le_mul (show j≤N by omega) (show i+j+2≤N by omega)
  change (Code.code (i+j)++Code.code (acc++List.range' i j)).length+1≤8*N^2
  simp only [List.length_append,show (Code.code (i+j)).length=i+j+1 by simp [Code.code]]
  have hN := Nat.mul_le_mul_left N (show 1≤N by omega)
  simp only [Nat.mul_one,←pow_two] at hN sq
  omega

theorem singleton {B δ α : Type} [Fintype B] [Code α] {enc : δ → List B} {a : δ → α}
    (h : Typed enc a) : Typed enc (fun s => [a s]) := by
  have t := append (ListPrimitives.constOn h [Sym.cons]) (append h (ListPrimitives.constOn h [Sym.nil]))
  convert t using 2 with x
  simp [Code.code]

theorem range {B δ : Type} [Fintype B] {enc : δ → List B} {i n : δ → ℕ} (start : Typed enc i) (count : Typed enc n) :
    Typed enc (fun s => List.range' (i s) (n s)) := by
  let raw := (Code.code : ℕ × List ℕ → List Sym)
  have src : Typed raw (id : ℕ × List ℕ → _) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let idx := CheckCircuit.fst src
  have one : Typed raw (fun _ => 1) := ListPrimitives.constOn src (Code.code (1 : ℕ))
  have step := pair (plus idx one) (join (CheckCircuit.snd src) (singleton idx))
  obtain ⟨f,hf,spec',_⟩ := BoundedIteration.polytime tick step 8 2 growth
  have seed := pair count (pair start (ListPrimitives.constOn start (Code.code ([] : List ℕ))))
  have body := applyCode (out := fun t : ℕ × ℕ × List ℕ => Code.code (tick^[t.1] t.2)) seed ⟨f,hf,spec'⟩
  have val := CheckCircuit.snd body
  convert val using 2 with x
  simp [spec]
end VHC.UnaryRange


namespace VHC.GraphProduct
open CookPvsNP CheckCircuit ListPrimitives
variable {B δ : Type} [Fintype B] {enc : δ → List B}
abbrev Arrow (α β : Type) [Code α] [Code β] (f : α → β) := Typed (Code.code : α → List Sym) f
theorem source (α : Type) [Code α] : Arrow α α id := ⟨id,id_poly,fun _ => rfl⟩
theorem flat {α β γ : Type} [Code α] [Code β] [Code γ] [CodeScan.HasReader α] [CodeScan.HasReader β]
    [CodeScan.HasReader γ] [Inhabited β] (g : α → β → List γ) (h : Arrow (α × β) (List γ) (fun x => g x.1 x.2))
    {ctx : δ → α} {xs : δ → List β} (c : Typed enc ctx) (data : Typed enc xs) :
    Typed enc (fun s => (xs s).flatMap (g (ctx s))) :=
  applyCode (out := fun x : α × List β => Code.code (x.2.flatMap (g x.1))) (pair c data) (FlatMap.polytime g h)

private theorem fixed (a : ℕ) (l : List ℕ) :
    l.flatMap (fun b => [(a,b)]) = l.map (fun b => (a,b)) := by
  induction l with | nil => rfl | cons b l ih => simp [ih]

theorem product {v w : δ → List ℕ} (vv : Typed enc v) (ww : Typed enc w) :
    Typed enc (fun s => (v s).product (w s)) := by
  have row : Arrow (List ℕ × ℕ) (List (ℕ × ℕ)) (fun x => x.1.map (fun b => (x.2,b))) := by
    let src := source (List ℕ × ℕ)
    have l := flat (fun (a b : ℕ) => [(a,b)]) (UnaryRange.singleton (source (ℕ × ℕ))) (CheckCircuit.snd src) (CheckCircuit.fst src)
    change Typed (Code.code : List ℕ × ℕ → List Sym) _
    simpa only [fixed,id_eq] using l
  have h := flat (fun (v : List ℕ) (a : ℕ) => v.map (fun b => (a,b))) row ww vv
  exact h

theorem eql {a b : δ → ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Flag enc (fun s => decide (a s=b s)) := by
  have h := both (le ha hb) (le hb ha)
  convert h using 2 with x
  by_cases ab : a x≤b x <;> by_cases ba : b x≤a x <;> simp [bit,ab,ba,Nat.le_antisymm_iff] at *

private theorem eqEdge {e d : δ → ℕ × ℕ} (a : Typed enc e) (b : Typed enc d) :
    Flag enc (fun s => decide (e s=d s)) := by
  have h := both (eql (CheckCircuit.fst a) (CheckCircuit.fst b)) (eql (CheckCircuit.snd a) (CheckCircuit.snd b))
  convert h using 2 with x
  by_cases h : (e x).1=(d x).1 <;> by_cases k : (e x).2=(d x).2 <;> simp [bit,Prod.ext_iff,h,k]

theorem member {e : δ → ℕ × ℕ} {E : δ → List (ℕ × ℕ)}
    (ee : Typed enc e) (es : Typed enc E) : Flag enc (fun s => decide (e s∈E s)) := by
  let block := fun (a b : ℕ × ℕ) => if a=b then [(0 : ℕ)] else []
  have worker : Arrow ((ℕ × ℕ) × (ℕ × ℕ)) (List ℕ) (fun z => block z.1 z.2) := by
    let src := source ((ℕ × ℕ) × (ℕ × ℕ))
    have h := UnaryPair.chooseWord (eqEdge (CheckCircuit.fst src) (CheckCircuit.snd src))
      (constOn src (Code.code [(0 : ℕ)])) (constOn src (Code.code ([] : List ℕ)))
    convert h using 2 with z
    dsimp [block]; split <;> simp_all
  have flag := nonempty (flat block worker ee es)
  have spec (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : (!(l.flatMap (block a)).isEmpty)=decide (a∈l) := by
    induction l with
    | nil => rfl
    | cons b l ih => by_cases h : a=b <;> simp [block,h,List.mem_cons,ih] at *
  simpa only [spec] using flag

theorem complement {E : δ → List (ℕ × ℕ)} {V : δ → List ℕ} (vs : Typed enc V) (es : Typed enc E) :
    Typed enc (fun s => ((V s).product (V s)).filter (fun (a,b) => a≠b ∧ (a,b)∉E s ∧ (b,a)∉E s)) := by
  let keep := fun (L : List (ℕ × ℕ)) (e : ℕ × ℕ) => decide (e.1≠e.2 ∧ e∉L ∧ (e.2,e.1)∉L)
  let block := fun L e => if keep L e then [e] else []
  have worker : Arrow (List (ℕ × ℕ) × (ℕ × ℕ)) (List (ℕ × ℕ)) (fun z => block z.1 z.2) := by
    let src := source (List (ℕ × ℕ) × (ℕ × ℕ))
    let L := CheckCircuit.fst src
    let e := CheckCircuit.snd src
    let a := CheckCircuit.fst e
    let b := CheckCircuit.snd e
    have yes := both (neg (eql a b)) (both (neg (member e L)) (neg (member (pair b a) L)))
    have h := UnaryPair.chooseWord yes (UnaryRange.singleton e) (constOn src (Code.code ([] : List (ℕ × ℕ))))
    convert h using 2 with z
    rcases z with ⟨L,a,b⟩
    by_cases eq : a=b <;> by_cases e : (a,b)∈L <;> by_cases t : (b,a)∈L <;> simp [block,keep,eq,e,t] at *
  have h := flat block worker es (product vs vs)
  have unroll (L : List (ℕ × ℕ)) (l : List (ℕ × ℕ)) : l.flatMap (block L)=l.filter (keep L) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : keep L a <;> simp [block,List.filter_cons,e,ih]
  simpa only [unroll,keep] using h
end VHC.GraphProduct


namespace VHC.ListTransforms
open CookPvsNP CheckCircuit ListPrimitives GraphProduct
variable {α β γ B δ : Type} [Code α] [Code β] [Code γ] [Fintype B] {enc : δ → List B}
variable [CodeScan.HasReader α] [CodeScan.HasReader β] [CodeScan.HasReader γ] [Inhabited β]

theorem choose {t : δ → Bool} {x y : δ → α} (c : Flag enc t) (a : Typed enc x) (b : Typed enc y) :
    Typed enc (fun s => if t s then x s else y s) := by
  convert UnaryPair.chooseWord c a b using 2 with s
  dsimp only; cases t s <;> rfl

theorem mapWith (g : α → β → γ) (h : Arrow (α × β) γ (fun t => g t.1 t.2))
    {x : δ → α} {l : δ → List β} (xx : Typed enc x) (ll : Typed enc l) :
    Typed enc (fun s => (l s).map (g (x s))) := by
  have r := flat (fun a b => [g a b]) (UnaryRange.singleton h) xx ll
  have eq (a : α) (bs : List β) : bs.flatMap (fun b => [g a b])=bs.map (g a) := by
    induction bs with | nil => rfl | cons b bs ih => simp [ih]
  simpa only [eq] using r

theorem mapList (g : β → γ) (h : Arrow β γ g) {l : δ → List β} (ll : Typed enc l) :
    Typed enc (fun s => (l s).map g) := by
  let src := source (ℕ × β)
  have row := applyCode (out := fun b => Code.code (g b)) (CheckCircuit.snd src) h
  exact mapWith (fun (_ : ℕ) b => g b) row (show Typed enc (fun _ => (0 : ℕ)) from constOn ll _) ll

theorem filterWith (b : α → β → Bool) (h : Flag (Code.code : α × β → List Sym) (fun z => b z.1 z.2))
    {x : δ → α} {l : δ → List β} (xx : Typed enc x) (ll : Typed enc l) :
    Typed enc (fun s => (l s).filter (b (x s))) := by
  let src := source (α × β)
  have cond := UnaryPair.chooseWord h (UnaryRange.singleton (CheckCircuit.snd src)) (constOn src (Code.code ([] : List β)))
  have worker : Arrow (α × β) (List β) (fun z => if b z.1 z.2 then [z.2] else []) := by
    convert cond using 2 with z
    dsimp only; cases b z.1 z.2 <;> rfl
  have r := flat (fun a x => if b a x then [x] else []) worker xx ll
  have eq (a : α) (xs : List β) : xs.flatMap (fun x => if b a x then [x] else [])=xs.filter (b a) := by
    induction xs with | nil => rfl | cons x xs ih => cases e : b a x <;> simp [e,ih]
  simpa only [eq] using r

private def advance (front : Bool) (keep : β → List β → Bool) : List β × List β → List β × List β
  | ([],ys) => ([],ys)
  | (x::xs,ys) => (xs,if keep x xs then (if front then x::ys else ys++[x]) else ys)

private def mass (a : List β × List β) := (Code.code a.1).length+(Code.code a.2).length
private theorem stable (front : Bool) (keep : β → List β → Bool) (a : List β × List β) :
    mass (advance front keep a) ≤ mass a := by
  rcases a with ⟨xs,ys⟩; cases xs with
  | nil => rfl
  | cons x xs =>
    cases front <;> cases h : keep x xs <;> simp [mass,advance,h,Code.code,List.append_assoc] <;> omega

private theorem scan (front : Bool) (test : β → List β → Bool)
    (testCode : Flag (Code.code : β × List β → List Sym) (fun x => test x.1 x.2))
    {l : δ → List β} (ll : Typed enc l) : Typed enc
      (fun s => ((advance front test)^[(Code.code (l s)).length] (l s,[])).2) := by
  let src := source (List β × List β)
  let rem := CheckCircuit.fst src
  let acc := CheckCircuit.snd src
  obtain ⟨head,tail⟩ := split rem default
  have selected := applyCode (out := fun x : β × List β => bit (test x.1 x.2)) (pair head tail) testCode
  let sing := UnaryRange.singleton head
  have insert : Typed (Code.code : List β × List β → List Sym)
      (fun s => if front then s.1.headD default::s.2 else s.2++[s.1.headD default]) := by
    cases front
    · exact join acc sing
    · exact join sing acc
  have body := pair tail (choose selected insert acc)
  have next := UnaryPair.chooseWord (nonempty rem) body src
  have step : Arrow (List β × List β) (List β × List β) (advance front test) := by
    convert next using 2 with x
    rcases x with ⟨xs,ys⟩; cases xs with
    | nil => rfl
    | cons x xs => cases h : test x xs <;> cases front <;> simp [advance,h]
  have growth (n) (a : List β × List β) (j : ℕ) (_ : j≤n) :
      (Code.code ((advance front test)^[j] a)).length+1 ≤ 1*((Code.code (n,a)).length+1)^1 := by
    have mon (k : ℕ) (a : List β × List β) : mass ((advance front test)^[k] a) ≤ mass a := by
      induction k generalizing a with | zero => rfl | succ k ih => exact (ih _).trans (stable front test a)
    have size (x : List β × List β) : (Code.code x).length=mass x := List.length_append
    change _≤1*((Code.code n++Code.code a).length+1)^1
    rw [List.length_append,size,size]; have := mon j a; simp only [Nat.one_mul,pow_one] <;> omega
  obtain ⟨f,hf,ef,_⟩ := BoundedIteration.polytime (advance front test) step 1 1 growth
  have ticks := CheckCircuit.map ll _ size_poly
  have seed := pair ticks (pair ll (constOn ll (Code.code ([] : List β))))
  have work := applyCode (out := fun p : ℕ × List β × List β => Code.code ((advance front test)^[p.1] p.2)) seed ⟨f,hf,ef⟩
  exact CheckCircuit.snd work

private theorem enough (l : List β) : l.length≤(Code.code l).length := by
  induction l with | nil => simp | cons a l ih => simp [Code.code,List.append_assoc] at * <;> omega

theorem reverse {l : δ → List β} (ll : Typed enc l) : Typed enc (fun s => (l s).reverse) := by
  let test := fun (_ : β) (_ : List β) => true
  have r := scan true test (constOn (source (β × List β)) (bit true)) ll
  have spec (xs ys : List β) (k : ℕ) (h : xs.length≤k) : ((advance true test)^[k] (xs,ys)).2=xs.reverse++ys := by
    induction k generalizing xs ys with
    | zero => have nil : xs=[] := List.length_eq_zero_iff.mp (by omega); simp [nil]
    | succ k ih => rw [Function.iterate_succ_apply]; cases xs <;> simp [advance,test,ih,List.reverse_cons,List.append_assoc] at *
                   all_goals first | exact ih [] _ (by simp) | simpa [List.append_assoc] using ih _ _ (by omega)
  have eq (xs : List β) := spec xs [] _ (enough xs)
  simpa only [eq,List.append_nil] using r

theorem dedup [DecidableEq β] {l : δ → List β} (ll : Typed enc l)
    (memberCode : Flag (Code.code : β × List β → List Sym) (fun z => decide (z.1∈z.2))) :
    Typed enc (fun s => (l s).dedup) := by
  let keep := fun (x : β) (xs : List β) => !(decide (x∈xs))
  have r := scan false keep (neg memberCode) ll
  have spec (xs ys : List β) (k : ℕ) (h : xs.length≤k) : ((advance false keep)^[k] (xs,ys)).2=ys++xs.dedup := by
    induction k generalizing xs ys with
    | zero => have nil : xs=[] := List.length_eq_zero_iff.mp (by omega); simp [nil]
    | succ k ih =>
      rw [Function.iterate_succ_apply]; cases xs with
      | nil => simpa [advance] using ih [] ys (by simp)
      | cons x xs =>
        have hk : xs.length≤k := by simpa using h
        by_cases mem : x∈xs
        · simpa [advance,keep,mem,List.dedup_cons_of_mem mem] using ih xs ys hk
        · simpa [advance,keep,mem,List.dedup_cons_of_notMem mem,List.append_assoc] using ih xs (ys++[x]) hk
  have eq (xs : List β) := spec xs [] _ (enough xs)
  simpa only [eq,List.nil_append] using r
end VHC.ListTransforms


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


namespace VHC.BoundedPredicate
open CookPvsNP

/-- An explicitly clocked Boolean worker on a typed election word. -/
structure Worker (α : Type) [Code α] where
  K : Type
  [fin : Fintype K]
  [dec : DecidableEq K]
  input : K
  output : K
  distinct : output ≠ input
  prog : StackProg K Sym
  test : α → Bool
  clock : ℕ → ℕ
  mono : Monotone clock
  run : ∀ x : α, ∃ t n, prog.Exec (fun j => if j=input then Code.code x else []) t n ∧
    t output=[if test x then .one else .stop] ∧ n≤clock (Code.code x).length
attribute [instance] Worker.fin Worker.dec

structure Delimited (α : Type) [Code α] where
  stop : Sym
  data : α → List Sym
  code : ∀ x, Code.code x=data x++[stop]
  free : ∀ x, stop ∉ data x

def unary : Delimited ℕ := ⟨.stop,(List.replicate · .one),fun _ => rfl,by simp⟩
def ranking : Delimited (List ℕ) := ⟨.nil,(List.flatMap (fun n => Sym.cons::Code.code n)),
  fun _ => rfl,by simp [Code.code]⟩

variable {α β : Type} [Code α] [Code β]

theorem compile [CodeScan.HasReader α] (W : Worker α) (c d : ℕ)
    (h : ∀ n, W.clock n≤c*(n+1)^d) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x)=[if W.test x then .one else .stop]) ∧
      ∀ w, (¬∃ x : α, w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes W.input W.output W.distinct W.prog _ c d
  intro x
  obtain ⟨t,n,run,out,clock⟩ := W.run x
  exact ⟨t,n,run,out,clock.trans (h _)⟩

namespace All
inductive Outer where | stream | param | arg | tmp | bad
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,param,arg,tmp,bad}
  complete := by intro j; cases j <;> simp

variable (A : Delimited α) (B : Delimited β) (W : Worker (α × β))
abbrev K := Outer ⊕ W.K
private abbrev i : K W := .inl stream
private abbrev p : K W := .inl param
private abbrev a : K W := .inl arg
private abbrev t : K W := .inl tmp
private abbrev b : K W := .inl bad
private abbrev raw : K W := .inr W.input
private abbrev flag : K W := .inr W.output
private def bank (s par x : List Sym) (fail : Bool) : Outer → List Sym
  | .stream => s | .param => par | .arg => x | .tmp => []
  | .bad => if fail then [.stop] else []
private def st (s par x : List Sym) (fail : Bool) : K W → List Sym :=
  Sum.elim (bank s par x fail) (fun _ => [])
private def parts : List (GateOutput.Part (K W)) := [.field (a W),.field (p W)]
private def collect (h : K W → Option Sym) (j : K W) : StackAct Sym :=
  if j=flag W then .pop else if j=b W ∧ h (flag W)=some .stop ∧ h (b W)=none then .push .stop else .keep
private noncomputable def row : StackProg (K W) Sym :=
  .seq (popProg (i W)) <| .seq (CutField.cut (i W) (t W) (a W) A.stop) <|
  .seq (GateOutput.build (raw W) (t W) (parts W)) <|
  .seq (StackFrame.right (W.prog.seq (StackReset.reset W.output))) <|
  .seq (.act (collect W)) (transferProg (a W) (fun _ => false))

private def rowClock (N : ℕ) := 4*W.clock N+30*(N+1)

private theorem row_run (x : α) (y : β) (tail : List Sym) (fail : Bool) (N : ℕ)
    (fit : (Code.code (x,y)).length≤N) :
    ∃ n ≤ rowClock W N, (row A W).Exec
      (st W (.cons::(Code.code x++tail)) (Code.code y) [] fail)
      (st W tail (Code.code y) [] (fail || !(W.test (x,y)))) n := by
  let w := Code.code (x,y)
  let ctx := fun s k => st W s (Code.code y) k fail
  let src := ctx (.cons::(Code.code x++tail)) []
  have pop := (stack_basic_macros (i W) src).2.1
  have ep : Function.update src (i W) (src (i W)).tail=ctx (Code.code x++tail) [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ep] at pop
  have cut := CutField.cut_at (i W) (t W) (a W) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (ctx (Code.code x++tail) []) A.stop (A.data x) (A.free x) tail
    (by change Code.code x++tail=_; rw [A.code]; simp) rfl
  let mid := ctx tail (Code.code x)
  have ec : Function.update (Function.update (ctx (Code.code x++tail) []) (i W) tail)
      (a W) (A.data x++A.stop::ctx (Code.code x++tail) [] (a W))=mid := by
    funext j; rcases j with j|j
    · cases j <;> first | rfl | change A.data x ++ [A.stop] = Code.code x; exact (A.code x).symm
    · rfl
  rw [ec] at cut
  obtain ⟨k,hk,pack⟩ := GateOutput.build_exec (raw W) (t W) (by intro e; cases e) (parts W) mid rfl (by
    intro u hu; simp [parts] at hu; rcases hu with rfl|rfl <;> simp [GateOutput.safe,a,p,t,raw])
  have fieldEq : (parts W).flatMap (GateOutput.word mid)=w := by
    change Code.code x++(Code.code y++[])=_; simp [w,Code.code]
  rw [fieldEq,show mid (raw W)=[] by rfl,List.append_nil] at pack
  let ext := bank tail (Code.code y) (Code.code x) fail
  have eq : Function.update mid (raw W) w = Sum.elim ext (fun j => if j=W.input then w else []) := by
    funext z; rcases z with z|z
    · rfl
    · by_cases h : z=W.input
      · subst z; simp [raw]
      · have ne : Sum.inr z ≠ raw W := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; change []=(if z=_ then w else []); rw [if_neg h]
  rw [eq] at pack
  obtain ⟨dst,n,run,out,hn⟩ := W.run (x,y)
  obtain ⟨m,hm,reset⟩ := StackReset.exec_then_reset W.output run N (by
    intro j hj; change (if j=W.input then w else []).length≤N; split <;> simp [w,fit])
  rw [out] at reset
  have sub := StackFrame.right_exec ext reset
  let s := Sum.elim ext (StackReset.saved W.output [if W.test (x,y) then Sym.one else .stop])
  let post := st W tail (Code.code y) (Code.code x) (fail || !(W.test (x,y)))
  have act : (StackProg.act (collect W)).Exec s post 1 := by
    have eq : StackProg.applyAct (collect W) s=post := by
      funext j; rcases j with j|j
      · cases j <;> cases fail <;> cases h : W.test (x,y) <;> simp [s,post,st,ext,bank,collect,b,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,h]
      · by_cases h : j=W.output
        · subst j; simp [s,post,st,collect,flag,StackReset.saved,StackProg.applyAct,StackAct.apply]
        · have ne : (Sum.inr j : K W) ≠ flag W := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg ne,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved W.output _ j=[]; exact if_neg h
    rw [← eq]; exact .act _ _
  have clear := stack_transfer (a W) (fun _ : K W => false) post
  have last : transferStore (a W) (fun _ => false) post=st W tail (Code.code y) [] (fail || !(W.test (x,y))) := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [last] at clear
  refine ⟨_,?_,StackProg.Exec.seq pop (.seq cut (.seq pack (.seq sub (.seq act clear))))⟩
  rw [fieldEq] at hk
  change k≤6*w.length+4*2+1 at hk
  have len : (Code.code x).length=(A.data x).length+1 := by rw [A.code]; simp
  have sm : (Code.code x).length≤w.length := by change _ ≤ (Code.code x++Code.code y).length; simp
  have wn := hn.trans (W.mono fit)
  change w.length≤N at fit
  change 1+1+(6*(A.data x).length+8+1+(k+1+(m+1+(1+1+(3*(Code.code x).length+1)))))≤4*W.clock N+30*(N+1)
  omega

private def more (h : K W → Option Sym) := decide (h (i W)=some Sym.cons)
private noncomputable def loop : StackProg (K W) Sym := .loop (more W) (row A W)
private theorem scan (xs : List α) (y : β) (fail : Bool) (N : ℕ)
    (hw : ∀ x∈xs, (Code.code (x,y)).length≤N) :
    ∃ n ≤ (rowClock W N+2)*xs.length+1, (loop A W).Exec
      (st W (Code.code xs) (Code.code y) [] fail)
      (st W [.nil] (Code.code y) [] (fail || !(xs.all (fun x => W.test (x,y))))) n := by
  induction xs generalizing fail with
  | nil => exact ⟨1,by simp,by simpa [loop,Code.code] using (StackProg.Exec.loopFalse (test := more W)
      (p := row A W) (s := st W [.nil] (Code.code y) [] fail) (by rfl))⟩
  | cons x xs ih =>
    have shape : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,r⟩ := row_run A W x y (Code.code xs) fail N (hw x (by simp))
    obtain ⟨m,hm,rest⟩ := ih (fail || !(W.test (x,y))) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have l := StackProg.Exec.loopTrue (test := more W) (by rfl) r rest
    exact ⟨1+k+1+m,by simp only [List.length_cons,Nat.mul_succ] <;> omega,by simpa [loop,shape,Bool.or_assoc] using l⟩

private def finish (h : K W → Option Sym) (j : K W) : StackAct Sym :=
  if j=b W ∧ h (b W)=none then .push .one else .keep
private noncomputable def machine : StackProg (K W) Sym := .seq (CutField.cut (i W) (t W) (p W) B.stop)
  (.seq (loop A W) (.act (finish W)))

def clock (N : ℕ) := (rowClock W N+2)*N+8*(N+1)+8

noncomputable def worker : Worker (β × List α) where
  K := K W
  input := i W
  output := b W
  distinct := by intro e; cases e
  prog := machine A B W
  test := fun ⟨y,xs⟩ => xs.all (fun x => W.test (x,y))
  clock := clock W
  mono := by intro n m h; unfold clock rowClock; gcongr; exact W.mono h
  run := by
    rintro ⟨y,xs⟩
    let w := Code.code (y,xs)
    let N := w.length
    let ini := st W w [] [] false
    have cut := CutField.cut_at (i W) (t W) (p W) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e) ini B.stop (B.data y) (B.free y)
      (Code.code xs) (by change Code.code y++Code.code xs=_; rw [B.code]; simp) rfl
    let base := st W (Code.code xs) (Code.code y) [] false
    have eq : Function.update (Function.update ini (i W) (Code.code xs)) (p W)
        (B.data y++B.stop::ini (p W))=base := by
      funext j; rcases j with j|j
      · cases j <;> first | rfl | change B.data y ++ [B.stop] = Code.code y; exact (B.code y).symm
      · rfl
    rw [eq] at cut
    have ei : ini=fun j => if j=i W then w else [] := by
      funext j; rcases j with j|j; · cases j <;> rfl
      rfl
    rw [ei] at cut
    have lens (ls : List α) : ls.length≤(Code.code ls).length ∧ ∀ x∈ls, (Code.code x).length≤(Code.code ls).length := by
      induction ls with
      | nil => simp
      | cons x ls ih =>
        have shape : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
        rw [shape]; simp only [List.length_cons,List.length_append,List.mem_cons]
        constructor
        · omega
        · intro z hz; rcases hz with rfl|hz
          · omega
          · have := ih.2 _ hz <;> omega
    have size : N=(Code.code y).length+(Code.code xs).length := List.length_append
    obtain ⟨n,hn,r⟩ := scan A W xs y false N (by
      intro x hx; have := (lens xs).2 x hx; change (Code.code x++Code.code y).length≤N; simp only [List.length_append] <;> omega)
    simp only [Bool.false_or] at r
    let ok := xs.all (fun x => W.test (x,y))
    let fin := st W [.nil] (Code.code y) [] (!ok)
    have f := StackProg.Exec.act (finish W) fin
    refine ⟨_,_,StackProg.Exec.seq cut (.seq r f),?_,?_⟩
    · change (if b W=b W ∧ (fin (b W)).head?=none then StackAct.push Sym.one else .keep).apply (fin (b W))=[if ok then .one else .stop]
      cases e : ok <;> simp [fin,st,bank,b,e,StackAct.apply]
    · have hy := congrArg List.length (B.code y); simp only [List.length_append,List.length_singleton] at hy
      have lt := (lens xs).1
      have ub := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show xs.length≤N by omega)) 1)
      change 6*(B.data y).length+8+1+(n+1+1)≤(rowClock W N+2)*N+8*(N+1)+8 <;> omega

end All
end VHC.BoundedPredicate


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


namespace VHC.OccurrenceCount
open CookPvsNP
abbrev K := MemberScan.Key Unit
abbrev i : K := .inl .input
private abbrev q : K := .inl .key
private abbrev t : K := .inl .scratch
private abbrev o : K := .inl .output
private abbrev acc : K := .inr ()
private def marks : ℕ → List Sym
  | 0 => [] | 1 => [.one] | _+2 => [.stop,.one]

private def act (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o then .pop else if j=acc ∧ h o=some .one then
    match h acc with | none => .push .one | some .one => .push .stop | _ => .keep
  else .keep

private def st (s key flags : List Sym) (n : ℕ) : K → List Sym :=
  MemberScan.state (fun _ => marks n) s key [] flags

private def live (h : K → Option Sym) := (h o).isSome
private def countFlags : StackProg K Sym := .loop live (.act act)

private theorem run_flags (s key flags : List Sym) (n : ℕ) :
    countFlags.Exec (st s key flags n) (st s key [] (n+flags.count .one)) (3*flags.length+1) := by
  induction flags generalizing n with
  | nil => simpa [countFlags] using (StackProg.Exec.loopFalse (test := live) (p := .act act)
      (s := st s key [] n) (by rfl))
  | cons x xs ih =>
    let m := if x=Sym.one then n+1 else n
    have step : (StackProg.act act).Exec (st s key (x::xs) n) (st s key xs m) 1 := by
      convert StackProg.Exec.act _ _ using 1
      funext j; rcases j with j|j
      · cases j <;> rfl
      · cases n with
        | zero => cases x <;> rfl
        | succ n => cases n <;> cases x <;> rfl
    have l := StackProg.Exec.loopTrue (test := live) (by rfl) step (ih m)
    cases x <;> simpa [countFlags,List.count_cons,m,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using l

def accepts (single : Bool) (n : ℕ) : Bool := if single then decide (n=1) else decide (0<n)
private def answer (single : Bool) (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o then .push (if (if single then decide (h acc=some .one) else (h acc).isSome) then .one else .stop) else .keep

def machine (single : Bool) : StackProg K Sym := .seq (CutField.cut i t q .stop)
  (.seq MemberScan.loop (.seq countFlags (.act (answer single))))

theorem machine_run (single : Bool) (n : ℕ) (xs : List ℕ) :
    let w := Code.code (n,xs)
    ∃ dst k, (machine single).Exec (fun j => if j=i then w else []) dst k ∧
      dst o=[if accepts single (xs.count n) then .one else .stop] ∧ k≤75*(w.length+1)^2 := by
  intro w
  let M := w.length+1
  let ds := List.replicate n Sym.one
  let ini := st w [] [] 0
  have cut := CutField.cut_at i t q (by decide) (by decide) (by decide) ini .stop ds
    (by simp [ds]) (Code.code xs) (by change (ds++[Sym.stop])++Code.code xs=_; simp) rfl
  have e : Function.update (Function.update ini i (Code.code xs)) q (ds++ .stop :: ini q) =
      st (Code.code xs) (Code.code n) [] 0 := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [e] at cut
  have ei : ini=fun j => if j=i then w else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ei] at cut
  obtain ⟨k,hk,tests⟩ := MemberScan.vertexTests (fun _ : Unit => marks 0) xs n [] []
  simp only [List.append_nil] at tests
  let flags := (xs.map (MemberScan.bit n)).reverse
  have hits (ls : List ℕ) : (ls.map (MemberScan.bit n)).count .one = ls.count n := by
    induction ls with
    | nil => rfl
    | cons a as ih => by_cases h : a=n <;> simp [MemberScan.bit,List.count_cons,ih,h,Ne.symm,eq_comm] at *
  have hit : flags.count .one=xs.count n := by simpa [flags] using hits xs
  have count := run_flags [.nil] (Code.code n) flags 0
  rw [hit,Nat.zero_add] at count
  let dst := st [.nil] (Code.code n) [] (xs.count n)
  have last := StackProg.Exec.act (answer single) dst
  refine ⟨_,_,StackProg.Exec.seq cut (.seq tests (.seq count last)),?_,?_⟩
  · change StackProg.applyAct (answer single) dst o = [if accepts single (xs.count n) then Sym.one else Sym.stop]
    dsimp only [dst]
    generalize he : xs.count n = z
    cases z with
    | zero => cases single <;> simp [st,MemberScan.state,marks,answer,o,acc,StackProg.applyAct,StackAct.apply,accepts]
    | succ z => cases z <;> cases single <;> simp [st,MemberScan.state,marks,answer,o,acc,StackProg.applyAct,StackAct.apply,accepts]
  · have lens (ls : List ℕ) : ls.length+ls.sum≤(Code.code ls).length := by
      induction ls with
      | nil => simp
      | cons a as ih =>
        have eq : Code.code (a::as)=Sym.cons::(Code.code a++Code.code as) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.length_cons,List.length_append,List.sum_cons]
        have : (Code.code a).length=a+1 := by simp [Code.code]
        omega
    have size : M=n+1+(Code.code xs).length+1 := by change (Code.code n++Code.code xs).length+1=_; simp [Code.code,Nat.add_assoc] <;> omega
    have sm := lens xs
    have hb := Nat.mul_le_mul (show 9*n+28≤37*M by omega) (show xs.length≤M by omega)
    rw [Nat.mul_assoc,← pow_two] at hb
    have mono : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    change 6*ds.length+8+1+(k+1+(3*flags.length+1+1+1))≤75*M^2
    simp only [ds,List.length_replicate,flags,List.length_reverse,List.length_map] <;> omega

end VHC.OccurrenceCount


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


namespace VHC.GraphWitnessGates
open CookPvsNP CheckCircuit BoundedPredicate

private def occurrence (one : Bool) : Worker (ℕ × List ℕ) where
  K := OccurrenceCount.K
  input := OccurrenceCount.i
  output := .inl .output
  distinct := by decide
  prog := OccurrenceCount.machine one
  test := fun ⟨n,L⟩ => OccurrenceCount.accepts one (L.count n)
  clock := fun N => 75*(N+1)^2
  mono := by intro _ _ h; exact Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  run := fun ⟨n,L⟩ => OccurrenceCount.machine_run one n L

private noncomputable def invert {X : Type} [Code X] (W : Worker X) : Worker X where
  K := Unit ⊕ W.K
  input := .inr W.input
  output := .inl ()
  distinct := by intro e; cases e
  prog := (StackFrame.right W.prog).seq (.act (fun h j => match j with
    | .inl _ => .push (if h (.inr W.output)=some .one then .stop else .one)
    | .inr _ => .keep))
  test := fun x => !(W.test x)
  clock := fun n => W.clock n+2
  mono := fun _ _ h => Nat.add_le_add_right (W.mono h) 2
  run := by
    intro x
    obtain ⟨s,n,hr,ho,ht⟩ := W.run x
    let z := fun _ : Unit => ([] : List Sym)
    have l := StackFrame.right_exec z hr
    have eq : Sum.elim z (fun j => if j=W.input then Code.code x else []) =
        fun j : Unit ⊕ W.K => if j=.inr W.input then Code.code x else [] := by
      funext j; rcases j with j|j
      · rfl
      · by_cases h : j=W.input <;> simp [h]
    rw [eq] at l
    refine ⟨_,_,StackProg.Exec.seq l (.act _ _),?_,by omega⟩
    change [if (s W.output).head?=some .one then Sym.stop else .one] = [if !(W.test x) then .one else .stop]
    rw [ho]; cases W.test x <;> rfl

private noncomputable def scan (one no : Bool) :=
  All.worker unary ranking (if no then invert (occurrence one) else occurrence one)

private theorem scan_code (one no : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ v : List ℕ × List ℕ,
      f (Code.code v)=bit (v.2.all (fun x => if no then !(OccurrenceCount.accepts one (v.1.count x))
        else OccurrenceCount.accepts one (v.1.count x))) := by
  have bound (n : ℕ) : (scan one no).clock n ≤ 370*(n+1)^3 := by
    let M := n+1
    have m1 : M≤M^2 := Nat.le_self_pow (by decide) _
    have m2 : M≤M^3 := Nat.le_self_pow (by decide) _
    have coef : 4*(75*M^2+2)+30*M+2≤342*M^2 := by dsimp [M] at * <;> omega
    have up := Nat.mul_le_mul coef (Nat.le_succ n)
    change (4*(75*M^2+2)+30*M+2)*n ≤ 342*M^2*M at up
    rw [Nat.mul_assoc,← Nat.pow_succ] at up
    change (4*(75*M^2+2)+30*M+2)*n ≤ 342*M^3 at up
    cases no
    · change (4*(75*M^2)+30*M+2)*n+8*M+8≤370*M^3
      have h := Nat.mul_le_mul_right n (show 4*(75*M^2)+30*M+2≤4*(75*M^2+2)+30*M+2 by omega)
      dsimp only [M] at * <;> omega
    · change (4*(75*M^2+2)+30*M+2)*n+8*M+8≤370*M^3
      dsimp only [M] at * <;> omega
  obtain ⟨f,hf,yes,_⟩ := compile (scan one no) 370 3 bound
  exact ⟨f,hf,fun ⟨v,w⟩ => by cases no <;> exact yes (v,w)⟩

private def lengthStep : CookSequential.Transducer Sym Unit :=
  ⟨(),fun _ _ => (),fun _ a => match a with | .cons => some .one | .nil => some .stop | _ => none⟩

private theorem length_spec (vs : List ℕ) :
    CookSequential.output lengthStep () (Code.code vs)=Code.code vs.length := by
  have digits (n : ℕ) (tail) : CookSequential.output lengthStep () (Code.code n++tail)=CookSequential.output lengthStep () tail := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : Code.code (n+1)=Sym.one::Code.code n := by simp [Code.code,List.replicate_succ]
      rw [eq]; exact ih
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : Code.code (v::vs)=Sym.cons::(Code.code v++Code.code vs) := by simp [Code.code,List.append_assoc]
    rw [eq]; change Sym.one :: CookSequential.output lengthStep () (Code.code v++Code.code vs)=_
    rw [digits,ih]; simp [Code.code,List.replicate_succ]

variable {B δ : Type} [Fintype B] {enc : δ → List B}
theorem length {V : δ → List ℕ} (v : Typed enc V) : Typed enc (fun s => (V s).length) :=
  applyCode (out := fun vs : List ℕ => Code.code vs.length) v
    ⟨_,CookSequential.polytime lengthStep Sym.one,length_spec⟩

def subsetB (a b : List ℕ) := a.all (fun x => decide (x∈b))
def apartB (a b : List ℕ) := a.all (fun x => decide (x∉b))
def uniqueB (a : List ℕ) := a.all (fun x => decide (a.count x=1))

theorem subset {A V : δ → List ℕ} (a : Typed enc A) (v : Typed enc V) : Flag enc (fun s => subsetB (A s) (V s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code false false
  apply applyCode (out := fun x : List ℕ × List ℕ => bit (subsetB x.2 x.1)) (pair v a)
  exact ⟨f,hf,fun x => by simpa [subsetB,OccurrenceCount.accepts,List.count_pos_iff] using yes x⟩

theorem apart {A V : δ → List ℕ} (a : Typed enc A) (v : Typed enc V) : Flag enc (fun s => apartB (A s) (V s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code false true
  apply applyCode (out := fun x : List ℕ × List ℕ => bit (apartB x.2 x.1)) (pair v a)
  exact ⟨f,hf,fun x => by simpa [apartB,OccurrenceCount.accepts,List.count_pos_iff] using yes x⟩

theorem nodup {A : δ → List ℕ} (a : Typed enc A) : Flag enc (fun s => uniqueB (A s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code true false
  exact applyCode (out := fun x : List ℕ × List ℕ => bit (x.2.all (fun d => decide (x.1.count d=1)))) (pair a a)
    ⟨f,hf,fun x => by simpa [OccurrenceCount.accepts] using yes x⟩

def edgeFree (I : List ℕ) (E : List (ℕ × ℕ)) := (E.filter (Filter.selected I I)).isEmpty
private def startsNil (w : List Sym) := bit (decide (w.head?=some .nil))
private theorem starts_poly : PolyTimeComputable startsNil := by
  let act : (Bool → Option Sym) → Bool → StackAct Sym := fun (h : Bool → Option Sym) (j : Bool) => if j then StackAct.push (if h false=some .nil then .one else .stop) else .keep
  apply stack_program_polytime (.act act) false true startsNil 1
  intro w; refine ⟨_,1,by omega,.act _ _,?_⟩
  by_cases h : w.head?=some Sym.nil <;> simp [StackProg.applyAct,act,startsNil,bit,StackAct.apply,h]

theorem edges {I : δ → List ℕ} {E : δ → List (ℕ × ℕ)} (ii : Typed enc I) (es : Typed enc E) :
    Flag enc (fun s => edgeFree (I s) (E s)) := by
  obtain ⟨f,hf,yes,_⟩ := Filter.filter_polytime
  have raw := applyCode (out := fun x : List ℕ × List ℕ × List (ℕ × ℕ) => Code.code (x.2.2.filter (Filter.selected x.1 x.2.1)))
    (pair ii (pair ii es)) ⟨f,hf,fun ⟨v,u,e⟩ => yes v u e⟩
  have eq (es : List (ℕ × ℕ)) : startsNil (Code.code es)=bit es.isEmpty := by cases es <;> rfl
  simpa only [eq,edgeFree] using map raw startsNil starts_poly

end VHC.GraphWitnessGates


namespace VHC.IndexedLists
open CookPvsNP CheckCircuit ListPrimitives GraphProduct ListTransforms
variable {B δ α : Type} [Fintype B] {enc : δ → List B} [Code α] [CodeScan.HasReader α] [Inhabited α]
theorem length {l : δ → List α} (h : Typed enc l) : Typed enc (fun s => (l s).length) := by
  have m := mapList (fun (_ : α) => (0 : ℕ)) (constOn (source α) (Code.code (0 : ℕ))) h
  simpa only [List.length_map] using GraphWitnessGates.length m

theorem getD {l : δ → List α} {i : δ → ℕ} (h : Typed enc l) (idx : Typed enc i) (base : α) :
    Typed enc (fun s => (l s).getD (i s) base) := by
  have drop (n : ℕ) (l : List α) : List.tail^[n] l=l.drop n := by
    induction n generalizing l with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply,ih]; cases l <;> simp
  have small (n : ℕ) (l : List α) (j : ℕ) (_ : j≤n) :
      (Code.code (List.tail^[j] l)).length+1≤1*((Code.code (n,l)).length+1)^1 := by
    rw [drop]; have sub := (List.drop_sublist j l).flatMap (fun x => Sym.cons::Code.code x)
    have le := sub.length_le
    change (_++[_]).length+1≤1*((Code.code n++(_++[_])).length+1)^1
    simp only [List.length_append,List.length_singleton,Nat.one_mul,pow_one] <;> omega
  obtain ⟨_,tail⟩ := split (source (List α)) base
  obtain ⟨f,hf,spec,_⟩ := BoundedIteration.polytime List.tail tail 1 1 small
  have result := applyCode (out := fun z : ℕ × List α => Code.code (List.tail^[z.1] z.2)) (pair idx h) ⟨f,hf,spec⟩
  have hd := (split result base).1
  have get (l : List α) (j : ℕ) : (l.drop j).headD base=l.getD j base := by
    induction j generalizing l with
    | zero => cases l <;> rfl
    | succ j ih => cases l with | nil => rfl | cons a l => exact ih l
  simpa only [drop,get] using hd
end VHC.IndexedLists


namespace VHC.VCMAWord
open CookPvsNP CheckCircuit ListPrimitives GraphProduct ListTransforms UnaryPair
variable {B δ α β : Type} [Fintype B] {enc : δ → List B} [Code α] [Code β]

private theorem num {x : δ → List Sym} (h : Word enc x) (n : ℕ) :
    Typed enc (fun _ => n) := constOn h (Code.code n)
private theorem indices {f : δ → ℕ} (h : Typed enc f) : Typed enc (fun x => List.range (f x)) := by
  simpa only [List.range_eq_range'] using UnaryRange.range (num h 0) h
private theorem prepend {a : δ → α} {l : δ → List α} (ha : Typed enc a) (hl : Typed enc l) :
    Typed enc (fun s => a s :: l s) := join (UnaryRange.singleton ha) hl
private theorem two {a b : δ → α} (ha : Typed enc a) (hb : Typed enc b) :
    Typed enc (fun s => [a s,b s]) := prepend ha (UnaryRange.singleton hb)
private theorem flatOne [CodeScan.HasReader α] [CodeScan.HasReader β] [Inhabited α]
    (f : α → List β) (h : Arrow α (List β) f) {xs : δ → List α} (l : Typed enc xs) :
    Typed enc (fun x => (xs x).flatMap f) := by
  let z := source (ℕ × α)
  exact flat (fun (_ : ℕ) a => f a)
    (applyCode (out := fun a => Code.code (f a)) (CheckCircuit.snd z) h) (num l 0) l
private theorem tagged {v : δ → ℕ} (tag : ℕ) (h : Typed enc v) :
    Typed enc (fun s => Nat.pair tag (v s)) := pairNat (num h tag) h
private theorem literalCode {v b : δ → ℕ} (h : Typed enc v) (k : Typed enc b) :
    Typed enc (fun s => lit (v s) (b s)) := tagged 0 (pairNat h k)
private theorem primeCode {v b : δ → ℕ} (h : Typed enc v) (k : Typed enc b) :
    Typed enc (fun s => prime (v s) (b s)) := tagged 4 (pairNat h k)
private theorem cv {v b : δ → ℕ} (h : Typed enc v) (k : Typed enc b) :
    Typed enc (fun s => VCMA.cV (v s) (b s)) := tagged 3 (pairNat h k)
private theorem varsCode {n m : δ → ℕ} (hn : Typed enc n) (hm : Typed enc m) :
    Typed enc (fun s => varCodes (n s) (m s)) :=
  join (mapList _ (tagged 0 (source ℕ)) (indices hn)) (mapList _ (tagged 1 (source ℕ)) (indices hm))
private theorem oppositeCode {x : δ → RawLit} (h : Typed enc x) : Typed enc (fun s => opposite (x s)) := by
  let sign := CheckCircuit.snd (CheckCircuit.snd h)
  have flip := choose (eql sign (num sign 0)) (num sign 1) (num sign 0)
  simpa only [opposite,decide_eq_true_eq] using
    literalCode (pairNat (CheckCircuit.fst h) (CheckCircuit.fst (CheckCircuit.snd h))) flip
private theorem verticesCode {a : δ → ℕ} {l : δ → Term} (ha : Typed enc a) (hl : Typed enc l) :
    Typed enc (fun s => gverts (l s) (a s)) := by
  let w := source (ℕ × ℕ)
  exact prepend (tagged 2 ha) (mapWith _ (cv (CheckCircuit.fst w) (CheckCircuit.snd w)) ha
    (indices (IndexedLists.length hl)))

private theorem literalEdges {a u : δ → ℕ} {l : δ → Term}
    (ha : Typed enc a) (hl : Typed enc l) (hu : Typed enc u) :
    Typed enc (fun s => ledges (a s) (l s) (u s)) := by
  let vertex := cv ha hu
  let w := source (ℕ × ℕ)
  have less : Flag (Code.code : ℕ × ℕ → List Sym) (fun x => decide (x.1 < x.2)) := by
    simpa only [← decide_not, Nat.not_le,id_eq] using neg (le (CheckCircuit.snd w) (CheckCircuit.fst w))
  let js := filterWith (fun (u j : ℕ) => decide (u<j)) less hu (indices (IndexedLists.length hl))
  let z := source ((ℕ × ℕ) × ℕ)
  let ctx := CheckCircuit.fst z
  have edges := mapWith (fun (p : ℕ × ℕ) (j : ℕ) => (p.1,VCMA.cV p.2 j))
    (pair (CheckCircuit.fst ctx) (cv (CheckCircuit.snd ctx) (CheckCircuit.snd z))) (pair vertex ha) js
  exact prepend (pair vertex (tagged 2 ha))
    (prepend (pair vertex (oppositeCode (IndexedLists.getD hl hu (0,0,0)))) edges)

private theorem gadgetEdges {a : δ → ℕ} {l : δ → Term} (ha : Typed enc a) (hl : Typed enc l) :
    Typed enc (fun s => gedges (l s) (a s)) := by
  let z := source ((ℕ × Term) × ℕ)
  let ctx := CheckCircuit.fst z
  have rows := flat (fun (p : ℕ × Term) (u : ℕ) => ledges p.1 p.2 u)
    (literalEdges (CheckCircuit.fst ctx) (CheckCircuit.snd ctx) (CheckCircuit.snd z))
    (pair ha hl) (indices (IndexedLists.length hl))
  exact prepend (pair (tagged 2 ha) (num ha VCMA.hatV)) rows

theorem graphMachine : Arrow Formula Graph graph := by
  let src := source Formula
  let n := CheckCircuit.fst src
  let m := CheckCircuit.fst (CheckCircuit.snd src)
  let ts := CheckCircuit.snd (CheckCircuit.snd src)
  let vs := varsCode n m
  let xs := indices n
  let aidx := indices (IndexedLists.length ts)
  let v := source ℕ
  let vx := tagged 0 v
  let v1 := literalCode v (num v 1)
  let v0 := literalCode v (num v 0)
  let p1 := primeCode v (num v 1)
  let p0 := primeCode v (num v 0)
  let ctx := source (Terms × ℕ)
  let a := CheckCircuit.snd ctx
  let t := IndexedLists.getD (CheckCircuit.fst ctx) a []
  have mainM := join (join (flatOne _ (two v1 v0) vs) (UnaryRange.singleton (num n VCMA.hatV)))
    (flat (fun (tt : Terms) i => gverts (tt.getD i []) i) (verticesCode a t) ts aidx)
  have addedM := flatOne _ (two p1 p0) xs
  have pairs := mapList _ (pair v1 v0) vs
  have primes := flatOne _ (two (pair p1 (literalCode vx (num v 1))) (pair p0 (literalCode vx (num v 0)))) xs
  have edgesM := join (join pairs primes)
    (flat (fun (tt : Terms) i => gedges (tt.getD i []) i) (gadgetEdges a t) ts aidx)
  exact pair mainM (pair addedM (pair edgesM (pair n (num n VCMA.hatV))))
end VHC.VCMAWord


namespace VHC.VCMAWord
open BudgetCoreExchange
def label : QSym → ℕ
  | .one => 0 | .sep => 1 | .pos => 2 | .neg => 3 | .xv => 4 | .yv => 5 | .endTerm => 6
theorem label_injective : Function.Injective label := by
  intro a b h; cases a <;> cases b <;> first | rfl | contradiction
def spelling (l : RawLit) : List ℕ :=
  (if l.2.2=0 then 3 else 2) :: (if l.1=0 then 4 else 5) :: List.replicate l.2.1 0
def render (x : Formula) : List ℕ :=
  List.replicate x.1 0 ++ [1] ++ List.replicate x.2.1 0 ++ [1] ++
    x.2.2.flatMap (fun t => t.flatMap spelling ++ [6])
def litOK (n m : ℕ) (l : RawLit) : Bool :=
  ((l.1=0 && decide (LT.lt l.2.1 n)) || (l.1=1 && decide (LT.lt l.2.1 m))) && decide (l.2.2≤1)
def formulaOK (x : Formula) : Bool := x.2.2.all (fun t => t.all (litOK x.1 x.2.1))
theorem render_forget (φ : DNF) : render (forget φ) = φ.encode.map label := by
  have one {n m : ℕ} (l : Lit n m) : spelling (literal l)=(DNF.encodeLit l).map label := by
    rcases l with ⟨v,b⟩; cases v <;> cases b <;> simp [spelling,literal,DNF.encodeLit,label]
  simp [render,forget,DNF.encode,List.flatMap_map,List.map_flatMap,Function.comp_def,one,label,List.append_assoc]
private theorem indexedLiteral {n m : ℕ} (l : Lit n m) : litOK n m (literal l)=true := by
  rcases l with ⟨v,sign⟩
  cases v with
  | inl i =>
    cases sign <;> change (((true && decide (LT.lt i.val n)) || (false && decide (LT.lt i.val m))) && true)=true <;> rw [decide_eq_true i.isLt] <;> rfl
  | inr i =>
    cases sign <;> change (decide (LT.lt i.val m) && true)=true <;> rw [decide_eq_true i.isLt] <;> rfl
theorem valid_forget (φ : DNF) : formulaOK (forget φ)=true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
  exact indexedLiteral a
private theorem liftList {A B : Type} (f : A → B) {xs : List B}
    (good : ∀ b∈xs, ∃ a, f a=b) : ∃ ys : List A, ys.map f=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    obtain ⟨a',ha⟩ := good a (by simp)
    obtain ⟨t',ht⟩ := ih (fun b hb => good b (List.mem_cons_of_mem _ hb))
    exact ⟨a'::t',by simp [ha,ht]⟩
private theorem liftLit {n m : ℕ} {l : RawLit} (h : litOK n m l) : ∃ a : Lit n m, literal a=l := by
  rcases l with ⟨kind,i,b⟩
  simp only [litOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨h,hb⟩ := h
  have signs : b=0 ∨ b=1 := by omega
  rcases h with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · rcases signs with rfl|rfl
    · exact ⟨(.inl ⟨i,hi⟩,false),rfl⟩
    · exact ⟨(.inl ⟨i,hi⟩,true),rfl⟩
  · rcases signs with rfl|rfl
    · exact ⟨(.inr ⟨i,hi⟩,false),rfl⟩
    · exact ⟨(.inr ⟨i,hi⟩,true),rfl⟩
theorem valid_lifts (x : Formula) (h : formulaOK x) : ∃ φ : DNF, forget φ=x := by
  rcases x with ⟨n,m,ts⟩
  simp only [formulaOK,List.all_eq_true] at h
  obtain ⟨terms,e⟩ := liftList (List.map (literal (n:=n) (m:=m)))
    (fun t ht => liftList literal (fun l hl => liftLit (h t ht l hl)))
  exact ⟨⟨n,m,terms⟩,by simp [forget,e]⟩
end VHC.VCMAWord


namespace VHC.PrefersScan
open CookPvsNP

/-- Prepending a candidate only changes a comparison at the first occurrence
of one of its two arguments. The rule also covers repeats and missing names. -/
theorem cons_iff (x a b : ℕ) (l : List ℕ) :
    Prefers (x::l) a b ↔ if x=b then False else if x=a then b∈l else Prefers l a b := by
  by_cases hb : x=b
  · subst x; simp [Prefers]
  · by_cases ha : x=a
    · subst x
      simp [Prefers,hb,Ne.symm hb,List.idxOf_cons_ne _ hb]
    · simp [Prefers,ha,hb,Ne.symm ha,Ne.symm hb,List.idxOf_cons_ne _ ha,List.idxOf_cons_ne _ hb]

inductive Cell where | leftMask | rightMask | seen | wins
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {leftMask,rightMask,seen,wins}
  complete := by intro j; cases j <;> simp

private def flag (b : Bool) : List Sym := if b then [.one] else []
def state (p q : List Sym) (b w : Bool) : Cell → List Sym
  | .leftMask => p | .rightMask => q | .seen => flag b | .wins => flag w
@[simp] theorem wins_head (p q : List Sym) (b w : Bool) : ((state p q b w) wins).head?.isSome = w := by
  cases w <;> rfl

private def setFlag (hd : Option Sym) (value : Bool) : StackAct Sym :=
  if value then if hd.isSome then .keep else .push .one else .pop
private theorem setFlag_eq (a b : Bool) : (setFlag (flag a).head? b).apply (flag a) = flag b := by
  cases a <;> cases b <;> rfl

private def update (h : Cell → Option Sym) : Cell → StackAct Sym
  | .leftMask | .rightMask => .pop
  | .seen => setFlag (h seen) (decide (h rightMask=some .one) || (h seen).isSome)
  | .wins => setFlag (h wins)
      (if h rightMask=some .one then false else if h leftMask=some .one then (h seen).isSome else (h wins).isSome)
private def more (h : Cell → Option Sym) := (h leftMask).isSome
def scan : StackProg Cell Sym := .loop more (.act update)

private theorem transition (a b x : ℕ) (xs ys : List Sym) (suffix : List ℕ) :
    (StackProg.act update).Exec
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b))) 1 := by
  have eq : StackProg.applyAct update
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b))) =
      state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b)) := by
    funext j; cases j <;>
      by_cases hb : x=b <;> by_cases ha : x=a <;> by_cases seen : b∈suffix <;> by_cases wins : Prefers suffix a b <;>
        simp_all [StackProg.applyAct,update,setFlag,state,flag,MemberScan.bit,cons_iff,StackAct.apply] <;> omega
  rw [← eq]; exact .act _ _

/-- Simultaneous reverse equality masks compute strict first-occurrence order. -/
theorem run (a b : ℕ) (xs suffix : List ℕ) :
    scan.Exec
      (state (xs.map (MemberScan.bit a)) (xs.map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state [] [] (decide (b∈xs.reverse++suffix)) (decide (Prefers (xs.reverse++suffix) a b)))
      (3*xs.length+1) := by
  induction xs generalizing suffix with
  | nil => exact .loopFalse (by rfl)
  | cons x xs ih =>
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (state ((x::xs).map (MemberScan.bit a)) ((x::xs).map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)) j).head?) = true by rfl)
      (transition a b x _ _ suffix) (ih (x::suffix))
    simpa [scan,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

end VHC.PrefersScan


namespace VHC.PrefersCode
open CookPvsNP
abbrev Side := MemberScan.Key Unit
abbrev K := Side ⊕ (Side ⊕ PrefersScan.Cell)
abbrev input : K := .inl (.inl .input)
abbrev out : K := .inl (.inr ())
private abbrev tmp : K := .inl (.inl .scratch)
private abbrev leftKey : K := .inl (.inl .key)
private abbrev rightKey : K := .inr (.inl (.inl .key))
private abbrev rightInp : K := .inr (.inl (.inl .input))
private abbrev leftBits : K := .inl (.inl .output)
private abbrev rightBits : K := .inr (.inl (.inl .output))
private abbrev leftDest : K := .inr (.inr .leftMask)
private abbrev rightDest : K := .inr (.inr .rightMask)
private def side (w q f : List Sym) : Side → List Sym := MemberScan.state (fun _ => []) w q [] f
private def banks (l r : Side → List Sym) (p : PrefersScan.Cell → List Sym) : K → List Sym :=
  Sum.elim l (Sum.elim r p)
private def answer (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=out then .push (if (h (.inr (.inr .wins))).isSome then .one else .stop) else .keep

def machine : StackProg K Sym :=
  .seq (CutField.cut input tmp leftKey .stop) <| .seq (CutField.cut input tmp rightKey .stop) <|
  .seq (copyProg input rightInp tmp) <| .seq (StackFrame.left MemberScan.loop) <|
  .seq (StackFrame.right (StackFrame.left MemberScan.loop)) <| .seq (copyProg leftBits leftDest tmp) <|
  .seq (copyProg rightBits rightDest tmp) <| .seq (StackFrame.right (StackFrame.right PrefersScan.scan)) (.act answer)

theorem run (a b : ℕ) (xs : List ℕ) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=input then w else []) d n ∧
      d out=[if Prefers xs a b then Sym.one else .stop] ∧ n≤150*(w.length+1)^2 := by
  intro w
  let P := PrefersScan.state [] [] false false
  let blank := side [] [] []
  let init := banks (side w [] []) blank P
  let rest := Code.code b ++ Code.code xs
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  have ca := CutField.cut_at input tmp leftKey (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := banks (side rest (Code.code a) []) blank P
  have ea : Function.update (Function.update init input rest) leftKey (ad++ .stop :: init leftKey)=mid := by
    funext j; rcases j with (j|j)|j; · cases j <;> rfl
    · rfl
    · rfl
  rw [ea] at ca
  have cb := CutField.cut_at input tmp rightKey (by decide) (by decide) (by decide) mid .stop bd (by simp [bd]) (Code.code xs)
    (by change (bd++[Sym.stop])++Code.code xs=_; simp) rfl
  let l := side (Code.code xs) (Code.code a) []
  let r := side (Code.code xs) (Code.code b) []
  let before := banks l (side [] (Code.code b) []) P
  have eb : Function.update (Function.update mid input (Code.code xs)) rightKey (bd++ .stop :: mid rightKey)=before := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eb] at cb
  have cp := stack_copy input rightInp tmp (by decide) (by decide) (by decide) before rfl
  have ep : Function.update before rightInp (before input ++ before rightInp) = banks l r P := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> first | rfl | exact List.append_nil _
  rw [ep] at cp
  let mask := fun u => (xs.map (MemberScan.bit u)).reverse
  let L := side [.nil] (Code.code a) (mask a)
  let R := side [.nil] (Code.code b) (mask b)
  obtain ⟨u,hu,lr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs a [] []
  obtain ⟨v,hv,rr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs b [] []
  simp only [List.append_nil] at lr rr
  have left := StackFrame.left_exec (Sum.elim r P) lr
  have right := StackFrame.right_exec L (StackFrame.left_exec P rr)
  let s := banks L R P
  have cl := stack_copy leftBits leftDest tmp (by decide) (by decide) (by decide) s rfl
  let s' := banks L R (PrefersScan.state (mask a) [] false false)
  have el : Function.update s leftDest (s leftBits ++ s leftDest) = s' := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [el] at cl
  have cr := stack_copy rightBits rightDest tmp (by decide) (by decide) (by decide) s' rfl
  have er : Function.update s' rightDest (s' rightBits ++ s' rightDest) =
      banks L R (PrefersScan.state (mask a) (mask b) false false) := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [er] at cr
  have ord := PrefersScan.run a b xs.reverse []
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,List.not_mem_nil,
    decide_false,show decide (Prefers [] a b)=false by simp [Prefers]] at ord
  have lift := StackFrame.right_exec L (StackFrame.right_exec R ord)
  let final := banks L R (PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b)))
  have endStep := StackProg.Exec.act answer final
  have eq : init = fun j => if j=input then w else [] := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eq] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq cp (.seq left (.seq right (.seq cl (.seq cr (.seq lift endStep)))))))
  refine ⟨_,_,all,?_,?_⟩
  · change [if (final (.inr (.inr .wins))).head?.isSome then _ else _] = _
    change [if ((PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b))) .wins).head?.isSome then _ else _] = _
    simp
  · let M := w.length+1
    have size : M=a+b+(Code.code xs).length+3 := by
      change (Code.code a ++ (Code.code b ++ Code.code xs)).length+1=_; simp [Code.code] <;> omega
    have counts (l : List ℕ) : l.sum+l.length ≤ (Code.code l).length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have eq : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.sum_cons,List.length_cons,List.length_append]; have hh : (Code.code x).length=x+1 := by simp [Code.code]
        omega
    have small := counts xs
    have am := Nat.mul_le_mul (show 9*a+28≤37*M by omega) (show xs.length≤M by omega)
    have bm := Nat.mul_le_mul (show 9*b+28≤37*M by omega) (show xs.length≤M by omega)
    have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    rw [Nat.mul_assoc,← pow_two] at am bm
    have ll : (s leftBits).length=xs.length := by change (mask a).length=_; simp [mask]
    have rl : (s' rightBits).length=xs.length := by change (mask b).length=_; simp [mask]
    change 6*ad.length+8+1+(6*bd.length+8+1+(6*(Code.code xs).length+3+1+(u+1+(v+1+
      (6*(s leftBits).length+3+1+(6*(s' rightBits).length+3+1+(3*xs.length+1+1+1))))))) ≤ 150*M^2
    rw [ll,rl]; simp only [ad,bd,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List ℕ, f (Code.code x)=[if Prefers x.2.2 x.1 x.2.1 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List ℕ, w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input out (by decide) machine _ 150 2 (fun ⟨a,b,xs⟩ => run a b xs)

end VHC.PrefersCode


namespace VHC.MarginCount
open CookPvsNP
inductive Outer where | src | akey | bkey | ballot | tmp | count
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {src,akey,bkey,ballot,tmp,count}
  complete := by intro j; cases j <;> simp
abbrev K := Outer ⊕ PrefersCode.K
abbrev i : K := .inl src
private abbrev j : K := .inl tmp
private abbrev row : K := .inl ballot
abbrev ctr : K := .inl count
private abbrev input : K := .inr PrefersCode.input
private abbrev flag : K := .inr PrefersCode.out
private def bank (w a b r c : List Sym) : Outer → List Sym
  | .src => w | .akey => a | .bkey => b | .ballot => r | .tmp => [] | .count => c
def st (w a b r c : List Sym) : K → List Sym := Sum.elim (bank w a b r c) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field (.inl akey),.field (.inl bkey),.field row]
private def tick (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k=flag then .pop else if k=ctr ∧ h flag=some .one then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i j row .nil) <| .seq (GateOutput.build input j parts) <|
  .seq (StackFrame.right (PrefersCode.machine.seq (StackReset.reset PrefersCode.out))) <|
  .seq (.act tick) (transferProg row (fun _ => false))

theorem one (a b : ℕ) (L : List ℕ) (tail : List Sym) (c M : ℕ)
    (hw : (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ 700*M^2, step.Exec
      (st (.cons :: (Code.code L ++ tail)) (Code.code a) (Code.code b) [] (Code.code c))
      (st tail (Code.code a) (Code.code b) [] (Code.code (if Prefers L a b then c+1 else c))) n := by
  let p := L.flatMap (fun x => Sym.cons :: Code.code x)
  let w := Code.code (a,b,L)
  let S := fun s r => st s (Code.code a) (Code.code b) r (Code.code c)
  let ist := S (.cons :: (Code.code L ++ tail)) []
  have pop := (stack_basic_macros i ist).2.1
  have eq : Function.update ist i (ist i).tail = S (Code.code L ++ tail) [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eq] at pop
  have cut := CutField.cut_at i j row (by decide) (by decide) (by decide) (S (Code.code L ++ tail) []) .nil p
    (by simp [p,Code.code]) tail (by change (p++[Sym.nil])++tail=_; simp) rfl
  let mid := S tail (Code.code L)
  have ec : Function.update (Function.update (S (Code.code L ++ tail) []) i tail) row (p++ .nil :: S (Code.code L ++ tail) [] row)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨m,hm,build⟩ := GateOutput.build_exec input j (by decide) parts mid rfl (by
    intro x h; simp [parts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,input,j,row])
  have word : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code a ++ (Code.code b ++ (Code.code L ++ [])) = _; simp [w,Code.code]
  rw [word,show mid input=[] by rfl,List.append_nil] at build
  let ext := bank tail (Code.code a) (Code.code b) (Code.code L) (Code.code c)
  have initial : Function.update mid input w = Sum.elim ext (fun k => if k=PrefersCode.input then w else []) := by
    funext k; rcases k with k|k; · rfl
    by_cases h : k=PrefersCode.input
    · subst k; rfl
    · have hh : (Sum.inr k : K) ≠ input := fun e => h (Sum.inr.inj e)
      rw [Function.update_of_ne hh]; change [] = (if k=PrefersCode.input then w else []); rw [if_neg h]
  rw [initial] at build
  obtain ⟨dst,n,check,ans,hn⟩ := PrefersCode.run a b L
  obtain ⟨k,hk,r⟩ := StackReset.exec_then_reset PrefersCode.out check M (by
    intro z hz; split <;> first | omega | simp)
  rw [ans] at r
  have worker := StackFrame.right_exec ext r
  let res := if Prefers L a b then Sym.one else .stop
  let done := Sum.elim ext (StackReset.saved PrefersCode.out [res])
  let post := st tail (Code.code a) (Code.code b) (Code.code L) (Code.code (if Prefers L a b then c+1 else c))
  have ticked : (StackProg.act tick).Exec done post 1 := by
    have eqt : StackProg.applyAct tick done = post := by
      funext z; rcases z with z|z
      · cases z <;> by_cases h : Prefers L a b <;> simp [tick,done,post,ext,flag,ctr,st,bank,res,StackProg.applyAct,StackAct.apply,h,StackReset.saved,Code.code,List.replicate_succ]
      · by_cases h : z=PrefersCode.out
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,tick,if_neg hh,ctr,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved PrefersCode.out [res] z = []; exact if_neg h
    rw [← eqt]; exact StackProg.Exec.act _ _
  have clear := stack_transfer row (fun _ : K => false) post
  have eqr : transferStore row (fun _ => false) post = st tail (Code.code a) (Code.code b) []
      (Code.code (if Prefers L a b then c+1 else c)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [eqr] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq build (.seq worker (.seq ticked clear))))
  refine ⟨_,?_,all⟩
  rw [word] at hm
  change m≤6*w.length+4*3+1 at hm
  have h := hn.trans (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left hw 2))
  have ls : (Code.code L).length = p.length+1 := by change (p++[Sym.nil]).length=_; simp
  have le : (Code.code L).length≤w.length := by change _ ≤ (Code.code a ++ (Code.code b ++ Code.code L)).length; simp <;> omega
  have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
  change w.length+1≤M at hw
  change 1+1+(6*p.length+8+1+(m+1+(k+1+(1+1+(3*(Code.code L).length+1))))) ≤ 700*M^2
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step

theorem scan_run (a b : ℕ) (xs : List (List ℕ)) (c M : ℕ)
    (small : ∀ L ∈ xs, (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ (700*M^2+2)*xs.length+1, scan.Exec
      (st (Code.code xs) (Code.code a) (Code.code b) [] (Code.code c))
      (st [.nil] (Code.code a) (Code.code b) [] (Code.code (c+margin xs a b))) n := by
  induction xs generalizing c with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons L xs ih =>
    have shape : Code.code (L::xs) = Sym.cons :: (Code.code L ++ Code.code xs) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,step⟩ := one a b L (Code.code xs) c M (small L (by simp))
    obtain ⟨n,hn,rest⟩ := ih (if Prefers L a b then c+1 else c) (fun z h => small z (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons :: (Code.code L ++ Code.code xs)) (Code.code a) (Code.code b) [] (Code.code c) j).head?) = true by rfl) step rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · rw [shape]
      by_cases h : Prefers L a b <;> simpa [scan,h,margin,List.filter_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e

noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut i j (.inl akey) .stop) <| .seq (CutField.cut i j (.inl bkey) .stop) <|
  .seq (pushProg ctr .stop) scan

theorem machine_run (a b : ℕ) (xs : List (List ℕ)) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=i then w else []) d n ∧
      d ctr=Code.code (margin xs a b) ∧ n≤750*(w.length+1)^3 := by
  dsimp only
  let w := Code.code (a,b,xs)
  let M := w.length+1
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  let av := Code.code a
  let bv := Code.code b
  let ballotList := Code.code xs
  let rest := bv ++ ballotList
  let init := st w [] [] [] []
  have ca := CutField.cut_at i j (.inl akey) (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := st rest av [] [] []
  have ea : Function.update (Function.update init i rest) (.inl akey) (ad++ .stop :: init (.inl akey))=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ea] at ca
  have cb := CutField.cut_at i j (.inl bkey) (by decide) (by decide) (by decide) mid .stop bd
    (by simp [bd]) ballotList (by change (bd++[Sym.stop])++ballotList=_; simp) rfl
  let pre := st ballotList av bv [] []
  have eb : Function.update (Function.update mid i ballotList) (.inl bkey) (bd++ .stop :: mid (.inl bkey))=pre := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eb] at cb
  have push := (stack_basic_macros ctr pre).1 Sym.stop
  have ep : Function.update pre ctr (.stop :: pre ctr) = st ballotList av bv [] (Code.code (0:ℕ)) := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ep] at push
  have bounds (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length ∧
      ∀ x ∈ ls, (Code.code x).length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z h; rcases h with rfl|h
        · omega
        · have := ih.2 z h <;> omega
  have size : M=av.length+bv.length+ballotList.length+1 := by
    change (av++(bv++ballotList)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,run⟩ := scan_run a b xs 0 M (by
    intro L h; have sm := (bounds xs).2 L h; change (Code.code L).length≤ballotList.length at sm
    change (av++(bv++Code.code L)).length+1≤M; simp only [List.length_append] <;> omega)
  have ei : init = fun k => if k=i then w else [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ei] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq push run))
  refine ⟨_,_,all,?_,?_⟩
  · change Code.code (0+margin xs a b)=_; rw [Nat.zero_add]
  · have l := (bounds xs).1
    change xs.length≤ballotList.length at l
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (700*M^2+2) (show xs.length≤M by omega)) 1)
    rw [show (700*M^2+2)*M=700*M^3+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have mono : M≤M^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
    have sa : ad.length+1=av.length := by change ad.length+1=(ad++[Sym.stop]).length; simp
    have sb : bd.length+1=bv.length := by change bd.length+1=(bd++[Sym.stop]).length; simp
    change 6*ad.length+8+1+(6*bd.length+8+1+(1+1+n)) ≤ 750*M^3
    omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), f (Code.code x) = Code.code (margin x.2.2 x.1 x.2.1)) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes i ctr (by decide) machine _ 750 3
  exact fun ⟨a,b,xs⟩ => machine_run a b xs

end VHC.MarginCount


namespace VHC.WeakContest
open CookPvsNP

private instance : DecidableEq MarginCount.K := inferInstance
private instance : Fintype MarginCount.K := inferInstance

abbrev K := Unit ⊕ (MarginCount.K ⊕ MarginCount.K)
abbrev result : K := .inl ()
abbrev first : K := .inr (.inl MarginCount.i)
abbrev second : K := .inr (.inr MarginCount.i)
private abbrev leftCount : K := .inr (.inl MarginCount.ctr)
private abbrev rightCount : K := .inr (.inr MarginCount.ctr)
private def banks (l r : MarginCount.K → List Sym) : K → List Sym :=
  Sum.elim (fun _ => []) (Sum.elim l r)
def initial (l r : List Sym) := banks (fun j => if j=MarginCount.i then l else [])
  (fun j => if j=MarginCount.i then r else [])

private def decideAct (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=result then .push (if h leftCount=some .stop then .one else .stop) else .keep
private noncomputable def work : StackProg K Sym :=
  .seq (StackFrame.right (StackFrame.left MarginCount.machine)) <|
  .seq (StackFrame.right (StackFrame.right MarginCount.machine)) <|
  .seq (UnaryCompare.sync leftCount rightCount) (.act decideAct)
noncomputable def machine := work.seq (StackReset.reset result)

/-- Run both margin counts, cancel pairs of unary marks, and keep exactly the
one-symbol answer. This worker can be reused for the next rival. -/
theorem run (a b : ℕ) (xs : List (List ℕ)) :
    let l := Code.code (a,b,xs)
    let r := Code.code (b,a,xs)
    ∃ k ≤ 6200*(l.length+1)^3, machine.Exec (initial l r)
      (StackReset.saved result [if margin xs a b ≤ margin xs b a then .one else .stop]) k := by
  intro l r
  let M := l.length+1
  have size : r.length=l.length := by
    change (Code.code b ++ (Code.code a ++ Code.code xs)).length = (Code.code a ++ (Code.code b ++ Code.code xs)).length
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  obtain ⟨pl,n,rl,ol,hl⟩ := MarginCount.machine_run a b xs
  obtain ⟨pr,m,rr,or',hr⟩ := MarginCount.machine_run b a xs
  let rs := fun j => if j=MarginCount.i then r else []
  have L := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.left_exec rs rl)
  have R := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.right_exec pl rr)
  let z := banks pl pr
  let x := margin xs a b
  let y := margin xs b a
  have q := UnaryCompare.sync_exec leftCount rightCount (by decide) z x y [] []
  have eq : UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits x []) (UnaryCompare.digits y []) = z := by
    funext k
    by_cases h : k=leftCount
    · subst k; simp only [UnaryCompare.fields,if_true,ite_true]; exact ol.symm
    · by_cases h' : k=rightCount
      · subst k; simp only [UnaryCompare.fields,if_neg h,ite_true]; exact or'.symm
      · simp [UnaryCompare.fields,h,h']
  rw [eq] at q
  let fin := UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits (x-y) []) (UnaryCompare.digits (y-x) [])
  have judge := StackProg.Exec.act decideAct fin
  have all := StackProg.Exec.seq L (.seq R (.seq q judge))
  have answer : StackProg.applyAct decideAct fin result = [if x≤y then .one else .stop] := by
    change [if (UnaryCompare.digits (x-y) []).head?=some Sym.stop then Sym.one else Sym.stop] = _
    by_cases h : x≤y
    · simp [Nat.sub_eq_zero_of_le h,h,UnaryCompare.digits]
    · have e : ∃ d, x-y=d+1 := ⟨x-y-1,by omega⟩
      obtain ⟨d,hd⟩ := e
      simp [hd,h,UnaryCompare.digits,List.replicate_succ]
  obtain ⟨k,hk,done⟩ := StackReset.exec_then_reset result all M (by
    intro j hj
    rcases j with j|(j|j)
    · exact Nat.zero_le _
    · change (if j=MarginCount.i then l else []).length ≤ M
      split <;> simp [M]
    · change (if j=MarginCount.i then r else []).length ≤ M
      split <;> simp [size,M])
  rw [answer] at done
  have sl : x ≤ xs.length := List.length_filter_le ..
  have ns (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      have f : Code.code (c::cs)=Sym.cons::(Code.code c++Code.code cs) := by simp [Code.code,List.append_assoc]
      rw [f]; simp only [List.length_cons,List.length_append] <;> omega
  have lens : (Code.code xs).length ≤ l.length := by
    change _ ≤ (Code.code a++(Code.code b++Code.code xs)).length; simp <;> omega
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<M from Nat.zero_lt_succ _) (by decide : 1≤3)
  change m≤750*(r.length+1)^3 at hr
  rw [size] at hr
  change n≤750*M^3 at hl
  change m≤750*M^3 at hr
  have lo : min x y≤l.length := (min_le_left _ _).trans (sl.trans ((ns xs).trans lens))
  change k ≤ 4*(n+1+(m+1+(3*min x y+1+1+1)))+3*M+2 at hk
  exact ⟨k,by change k≤6200*M^3; dsimp only [M] at * <;> omega,done⟩

end VHC.WeakContest


namespace VHC.WeakOpponents
open CookPvsNP
inductive Outer where | stream | pref | profile | key | tmp | failed
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,pref,profile,key,tmp,failed}
  complete := by intro j; cases j <;> simp
private instance : DecidableEq WeakContest.K := inferInstance
private instance : Fintype WeakContest.K := inferInstance
abbrev K := Outer ⊕ WeakContest.K
private abbrev i : K := .inl stream
private abbrev t : K := .inl tmp
private abbrev u : K := .inl key
private abbrev flag : K := .inr WeakContest.result
private abbrev l : K := .inr WeakContest.first
private abbrev r : K := .inr WeakContest.second
def bank (w p v k : List Sym) (bad : Bool) : Outer → List Sym
  | .stream => w | .pref => p | .profile => v | .key => k | .tmp => []
  | .failed => if bad then [.one] else []
def st (w p v k : List Sym) (bad : Bool) : K → List Sym := Sum.elim (bank w p v k bad) (fun _ => [])
private def leftParts : List (GateOutput.Part K) := [.field u,.field (.inl pref),.field (.inl profile)]
private def rightParts : List (GateOutput.Part K) := [.field (.inl pref),.field u,.field (.inl profile)]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=.inl failed ∧ h flag=some .stop ∧ h (.inl failed)=none then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <|
  .seq (GateOutput.build l t leftParts) <| .seq (GateOutput.build r t rightParts) <|
  .seq (StackFrame.right WeakContest.machine) <| .seq (.act collect) (transferProg u (fun _ => false))

theorem one (p d : ℕ) (xs : List (List ℕ)) (tail : List Sym) (bad : Bool) (M : ℕ)
    (hw : (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ 6300*M^3, step.Exec (st (.cons :: (Code.code d ++ tail)) (Code.code p) (Code.code xs) [] bad)
      (st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p))) n := by
  let ctx := fun w k => st w (Code.code p) (Code.code xs) k bad
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have ep : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ep] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  let A := Code.code (d,p,xs)
  let B := Code.code (p,d,xs)
  let ext := bank tail (Code.code p) (Code.code xs) (Code.code d) bad
  obtain ⟨ca,ha,first⟩ := GateOutput.build_exec l t (by decide) leftParts mid rfl (by
    intro x h; simp [leftParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,l,t,u])
  have wa : leftParts.flatMap (GateOutput.word mid)=A := by
    change Code.code d ++ (Code.code p ++ (Code.code xs ++ []))=_; simp [A,Code.code]
  rw [wa,show mid l=[] by rfl,List.append_nil] at first
  let mid' := Function.update mid l A
  obtain ⟨cb,hb,second⟩ := GateOutput.build_exec r t (by decide) rightParts mid' rfl (by
    intro x h; simp [rightParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,r,t,u])
  have wb : rightParts.flatMap (GateOutput.word mid')=B := by
    change Code.code p ++ (Code.code d ++ (Code.code xs ++ []))=_; simp [B,Code.code]
  rw [wb,show mid' r=[] by rfl,List.append_nil] at second
  have packed : Function.update mid' r B = Sum.elim ext (WeakContest.initial A B) := by
    funext z; rcases z with z|(z|(z|z))
    · rfl
    · rfl
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inl z)) : K) ≠ l := fun e => h (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))
        change mid' _ = (if z=MarginCount.i then A else [])
        rw [if_neg h]; exact Function.update_of_ne hh _ _
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inr z)) : K) ≠ r := fun e => h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
        rw [Function.update_of_ne hh]; change []=(if z=MarginCount.i then B else []); rw [if_neg h]
  rw [packed] at second
  obtain ⟨n,hn,contest⟩ := WeakContest.run d p xs
  have lift := StackFrame.right_exec ext contest
  let res := if margin xs d p ≤ margin xs p d then Sym.one else .stop
  let s := Sum.elim ext (StackReset.saved WeakContest.result [res])
  let post := st tail (Code.code p) (Code.code xs) (Code.code d) (bad || decide (margin xs p d < margin xs d p))
  have update : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s = post := by
      funext z; rcases z with z|z
      · cases z <;> cases bad <;> by_cases h : margin xs d p ≤ margin xs p d <;>
          simp [post,s,ext,bank,st,collect,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,res,h,Nat.lt_of_not_ge,Nat.not_lt.mpr]
      · by_cases h : z=WeakContest.result
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg hh,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakContest.result [res] z=[]; exact if_neg h
    rw [← eq]; exact StackProg.Exec.act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have dest : transferStore u (fun _ => false) post = st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [dest] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq first (.seq second (.seq lift (.seq update clear)))))
  refine ⟨_,?_,all⟩
  rw [wa] at ha; rw [wb] at hb
  change ca≤6*A.length+4*3+1 at ha
  change cb≤6*B.length+4*3+1 at hb
  have size : B.length=A.length := by
    change (Code.code p++(Code.code d++Code.code xs)).length=(Code.code d++(Code.code p++Code.code xs)).length
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ds : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have dsmall : (Code.code d).length≤A.length := by change _ ≤ (Code.code d++(Code.code p++Code.code xs)).length; simp
  change A.length+1≤M at hw
  have hn' := hn.trans (Nat.mul_le_mul_left 6200 (Nat.pow_le_pow_left hw 3))
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
  change 1+1+(6*dd.length+8+1+(ca+1+(cb+1+(n+1+(1+1+(3*(Code.code d).length+1)))))) ≤ 6300*M^3
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step
def defeats (p : ℕ) (xs : List (List ℕ)) (d : ℕ) := decide (margin xs p d < margin xs d p)

theorem run (p : ℕ) (xs : List (List ℕ)) (C : List ℕ) (bad : Bool) (M : ℕ)
    (hw : ∀ d ∈ C, (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ (6300*M^3+2)*C.length+1, scan.Exec (st (Code.code C) (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] (bad || C.any (defeats p xs))) n := by
  induction C generalizing bad with
  | nil => simpa [Code.code] using (show ∃ n ≤ 1, scan.Exec (st [.nil] (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] bad) n from ⟨1,by decide,.loopFalse (by rfl)⟩)
  | cons d ds ih =>
    have shape : Code.code (d::ds)=Sym.cons::(Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one p d xs (Code.code ds) bad M (hw d (by simp))
    obtain ⟨n,hn,rest⟩ := ih (bad || defeats p xs d) (fun u h => hw u (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons::(Code.code d++Code.code ds)) (Code.code p) (Code.code xs) [] bad j).head?) = true by rfl) row rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simpa [scan,shape,Bool.or_assoc] using e

end VHC.WeakOpponents


namespace VHC.WeakCondorcetCode
open CookPvsNP WeakOpponents WeakOpponents.Outer
private abbrev OuterK := WeakOpponents.K
private instance : DecidableEq OuterK := inferInstance
private instance : Fintype OuterK := inferInstance
abbrev K := MemberScan.Key OuterK
private abbrev raw : OuterK := .inl profile
private abbrev pkey : OuterK := .inl pref
private abbrev listKey : OuterK := .inl stream
private abbrev tmpKey : OuterK := .inl tmp
private abbrev mark : OuterK := .inl key
private abbrev failKey : OuterK := .inl failed
abbrev input : K := .inr raw
abbrev output : K := .inr mark

def accepts (p : ℕ) (C : List ℕ) (V : List (List ℕ)) := decide (p∈C) && !(C.any (defeats p V))

theorem accepts_iff (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    accepts p C V ↔ WeakCondorcet C.toFinset V p := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,defeats,
    decide_eq_false_iff_not,Nat.not_lt,WeakCondorcet,List.mem_toFinset]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d hd _ => h d hd⟩
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    by_cases eq : d=p
    · subst d; rfl
    · exact h d hd eq

private def setup : StackProg OuterK Sym :=
  .seq (CutField.cut raw tmpKey pkey .stop) (CutField.cut raw tmpKey listKey .nil)
private def seedFailure (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .pop else if k=failKey ∧ h mark=some .stop then .push .one else .keep
private def finish (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .push (if h failKey=none then .one else .stop) else .keep

noncomputable def machine : StackProg K Sym :=
  .seq (StackFrame.right setup) <| .seq (MemberScan.probe listKey pkey mark) <|
  StackFrame.right (.seq (.act seedFailure) (.seq scan (.act finish)))

theorem machine_run (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    let w := Code.code (p,C,V)
    ∃ dst n, machine.Exec (fun j => if j=input then w else []) dst n ∧
      dst output=[if accepts p C V then .one else .stop] ∧ n≤6500*(w.length+1)^4 := by
  intro w
  let M := w.length+1
  let px := Code.code p
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let d := List.replicate p Sym.one
  let ini := st [] [] w [] false
  let rest := cs ++ vs
  have cp := CutField.cut_at raw tmpKey pkey (by decide) (by decide) (by decide) ini .stop d (by simp [d]) rest
    (by change (d++[Sym.stop])++rest=_; simp) rfl
  let mid := st [] px rest [] false
  have e : Function.update (Function.update ini raw rest) pkey (d++ .stop :: ini pkey)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e] at cp
  have cc := CutField.cut_at raw tmpKey listKey (by decide) (by decide) (by decide) mid .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let base := st cs px vs [] false
  have e' : Function.update (Function.update mid raw vs) listKey (ds++ .nil :: mid listKey)=base := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e'] at cc
  let zero := fun _ : MemberScan.Reg => ([] : List Sym)
  have parse := StackFrame.right_exec zero (StackProg.Exec.seq cp cc)
  have eqFrame (s : OuterK → List Sym) : MemberScan.state s [] [] [] [] = Sum.elim zero s := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  have iniEq : Sum.elim zero ini = fun j => if j=input then w else [] := by
    funext j; rcases j with j|(j|j); · cases j <;> rfl
    · cases j <;> rfl
    · rfl
  rw [iniEq] at parse
  obtain ⟨k,hk,probe⟩ := MemberScan.probe_exec listKey pkey mark base C p rfl rfl
  rw [eqFrame,eqFrame] at probe
  let recd := Function.update base mark ((if p∈C then Sym.one else .stop)::base mark)
  have go : (StackProg.act seedFailure).Exec recd (st cs px vs [] (decide (p∉C))) 1 := by
    have eq : StackProg.applyAct seedFailure recd = st cs px vs [] (decide (p∉C)) := by
      funext z; rcases z with z|z
      · by_cases h : p∈C
        · have hh : decide (p∉C)=false := by simp [h]
          cases z <;> simp only [recd,if_pos h,hh] <;> rfl
        · have hh : decide (p∉C)=true := by simp [h]
          cases z <;> simp only [recd,if_neg h,hh] <;> rfl
      · rfl
    rw [← eq]; exact StackProg.Exec.act _ _
  have lens (ls : List ℕ) : ls.sum+ls.length≤(Code.code ls).length ∧ ∀ z∈ls, (Code.code z).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      have nx : (Code.code x).length=x+1 := by simp [Code.code]
      rw [eq]; simp only [List.length_cons,List.sum_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=px.length+cs.length+vs.length+1 := by change (px++(cs++vs)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,op⟩ := WeakOpponents.run p V C (decide (p∉C)) M (by
    intro x hx; have sm := (lens C).2 x hx; change (Code.code x).length≤cs.length at sm
    change (Code.code x++(px++vs)).length+1≤M; simp only [List.length_append] <;> omega)
  let bad := decide (p∉C) || C.any (defeats p V)
  let fin := st [.nil] px vs [] bad
  have last := StackProg.Exec.act finish fin
  have restRun := StackFrame.right_exec zero (StackProg.Exec.seq go (.seq op last))
  have all := StackProg.Exec.seq parse (.seq probe restRun)
  refine ⟨_,_,all,?_,?_⟩
  · change [if (fin failKey).head?=none then Sym.one else .stop]=_
    by_cases h : p∈C <;> cases he : C.any (defeats p V) <;> simp [fin,bad,accepts,failKey,st,WeakOpponents.bank,he,h]
  · have l := (lens C).1
    change C.sum+C.length≤cs.length at l
    have cslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have psize : px.length=p+1 := by simp [px,Code.code]
    have kbound := Nat.mul_le_mul (show 9*p+40≤49*M by omega) (show C.length≤M by omega)
    rw [Nat.mul_assoc,← pow_two] at kbound
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (6300*M^3+2) (show C.length≤M by omega)) 1)
    rw [show (6300*M^3+2)*M=6300*M^4+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have m1 : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
    have m2 : M^2≤M^4 := Nat.pow_le_pow_right (by omega) (by decide)
    change k ≤ (9*p+40)*C.length+3*C.sum+6*cs.length+9*p+32 at hk
    change 6*d.length+8+1+(6*ds.length+8)+1+(k+1+(1+1+(n+1+1)))≤6500*M^4
    simp only [d,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List ℕ × List (List ℕ), f (Code.code x)=[if accepts x.1 x.2.1 x.2.2 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × List ℕ × List (List ℕ), w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input output (by decide) machine _ 6500 4 (fun ⟨p,C,V⟩ => machine_run p C V)

end VHC.WeakCondorcetCode


namespace VHC.YoungControl.CheckBool
open Parse

def profileParser : Parser Profile := listParser (listParser natParser)
private def pairParser := prodParser profileParser profileParser

def complete (C : List ℕ) (P : Profile) : Bool :=
  P.all (fun v => decide (v.Nodup ∧ v.toFinset=C.toFinset))

theorem complete_spec (C : List ℕ) (P : Profile) : complete C P ↔ CompleteVotes C.toFinset P := by
  simp [complete,CompleteVotes,IsRanking]

/-- The challenger matters precisely when the decoded profile is larger,
is an eligible subsequence, and has at least one weak Condorcet winner. -/
def beats (C : List ℕ) (P W Z : Profile) : Bool :=
  decide (W.length < Z.length) && decide (Z.Sublist P) && C.any (fun d => WeakCondorcetCode.accepts d C Z)

theorem beats_spec (C : List ℕ) (P W Z : Profile) :
    beats C P W Z ↔ W.length < Z.length ∧ Z.Sublist P ∧ ∃ d∈C.toFinset, WeakCondorcet C.toFinset Z d := by
  simp [beats,WeakCondorcetCode.accepts_iff,and_assoc]

def safe (C : List ℕ) (P W : Profile) (z : List Sym) : Bool :=
  match decode profileParser z with
  | some Z => !(beats C P W Z)
  | none => true

theorem safe_spec (C : List ℕ) (P W : Profile) (z : List Sym) : safe C P W z ↔
    ∀ Z : Profile, z=Code.code Z → Z.Sublist P → ∀ d∈C.toFinset, WeakCondorcet C.toFinset Z d → Z.length ≤ W.length := by
  cases e : decode profileParser z with
  | none =>
    simp only [safe,e,Bool.true_eq, true_iff]
    intro Z h
    have someZ := (decode_spec profileParser z Z).2 h
    rw [e] at someZ
    contradiction
  | some Z =>
    have he := (decode_spec profileParser z Z).1 e
    have unique (Z' : Profile) (h : z=Code.code Z') : Z'=Z :=
      Option.some.inj (((decode_spec profileParser z Z').2 h).symm.trans e)
    simp only [safe,e,Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · intro no Z' hz hs d hd win
      obtain rfl := unique Z' hz
      by_contra! large
      exact no ((beats_spec ..).2 ⟨large,hs,d,hd,win⟩)
    · intro all bad
      obtain ⟨large,hs,d,hd,win⟩ := (beats_spec ..).1 bad
      exact (Nat.not_le_of_gt large) (all Z he hs d hd win)

structure Fields where
  candidates : List ℕ
  fixed : Profile
  pool : Profile
  preferred : ℕ
  valid : Bool
  budget : ℕ → Bool

def Fields.setting (f : Fields) : Setting :=
  ⟨f.candidates.toFinset,f.fixed,f.pool,f.preferred,f.valid,fun n => f.budget n⟩

def body (f : Fields) (A W : Profile) (z : List Sym) : Bool :=
  f.valid && decide (A.Sublist f.pool) && f.budget A.length && decide (W.Sublist (f.fixed++A)) &&
    WeakCondorcetCode.accepts f.preferred f.candidates W && safe f.candidates (f.fixed++A) W z

/-- A total decision procedure on all three raw words. The first two parses
must consume their complete inputs. The third parser implements the vacuous
challenge rule from the mission definition. -/
def evaluate {α : Type} [Code α] (r : Parser α) (fields : α → Fields) (w y z : List Sym) : Bool :=
  match decode r w, decode pairParser y with
  | some x, some (A,W) => body (fields x) A W z
  | _, _ => false

theorem evaluate_spec {α : Type} [Code α] (r : Parser α) (fields : α → Fields) (w y z : List Sym) :
    evaluate r fields w y z ↔ check (fun x => (fields x).setting) w y z := by
  constructor
  · intro yes
    unfold evaluate at yes
    cases ex : decode r w with
    | none => simp [ex] at yes
    | some x =>
      cases ey : decode pairParser y with
      | none => simp [ex,ey] at yes
      | some aw =>
        obtain ⟨A,W⟩ := aw
        refine ⟨x,A,W,(decode_spec ..).1 ex,(decode_spec ..).1 ey,?_⟩
        simpa [ex,ey,body,Fields.setting,WeakCondorcetCode.accepts_iff,safe_spec,and_assoc] using yes
  · rintro ⟨x,A,W,rfl,rfl,h⟩
    rw [evaluate,(decode_spec r _ x).2 rfl,(decode_spec pairParser _ (A,W)).2 rfl]
    simpa [body,Fields.setting,WeakCondorcetCode.accepts_iff,safe_spec,and_assoc] using h

abbrev AddInput := List ℕ × Profile × Profile × ℕ × ℕ
abbrev DelInput := List ℕ × Profile × ℕ × ℕ

def addParser : Parser AddInput :=
  prodParser (listParser natParser) (prodParser profileParser (prodParser profileParser (prodParser natParser natParser)))
def delParser : Parser DelInput :=
  prodParser (listParser natParser) (prodParser profileParser (prodParser natParser natParser))

def addFields (x : AddInput) : Fields :=
  let (C,V,U,k,p) := x
  ⟨C,V,U,p,decide (p∈C) && complete C (V++U),fun n => decide (n≤k)⟩
def delFields (x : DelInput) : Fields :=
  let (C,V,k,p) := x
  ⟨C,[],V,p,decide (p∈C) && complete C V,fun n => decide (V.length≤n+k)⟩

theorem add_spec (w y z : List Sym) : evaluate addParser addFields w y z ↔ check add w y z := by
  rw [evaluate_spec]
  have eq : (fun x => (addFields x).setting)=add := by
    funext ⟨C,V,U,k,p⟩
    simp [addFields,add,Fields.setting,complete_spec]
  rw [eq]

theorem del_spec (w y z : List Sym) : evaluate delParser delFields w y z ↔ check del w y z := by
  rw [evaluate_spec]
  have eq : (fun x => (delFields x).setting)=del := by
    funext ⟨C,V,k,p⟩
    simp [delFields,del,Fields.setting,complete_spec]
  rw [eq]
end VHC.YoungControl.CheckBool


namespace VHC.BoundedPredicate.ReversedPair
open CookPvsNP

inductive Outer where | input | first | scratch | result
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {input,first,scratch,result}
  complete := by intro j; cases j <;> simp

variable {α β : Type} [Code α] [Code β]
variable (D : Delimited α) (L : Worker (α × β)) (R : Worker (β × α))
abbrev K := Outer ⊕ (L.K ⊕ R.K)
private abbrev i : K L R := .inl input
private abbrev a : K L R := .inl first
private abbrev t : K L R := .inl scratch
private abbrev o : K L R := .inl result
private abbrev l : K L R := .inr (.inl L.input)
private abbrev r : K L R := .inr (.inr R.input)
private def partsL : List (GateOutput.Part (K L R)) := [.field (a L R),.field (i L R)]
private def partsR : List (GateOutput.Part (K L R)) := [.field (i L R),.field (a L R)]
private def ext (s x : List Sym) : Outer → List Sym
  | .input => s | .first => x | _ => []
private def banks (s x : List Sym) (lhs : L.K → List Sym) (rhs : R.K → List Sym) : K L R → List Sym :=
  Sum.elim (ext s x) (Sum.elim lhs rhs)
private def finish (h : K L R → Option Sym) (j : K L R) : StackAct Sym :=
  if j=o L R then .push (if h (.inr (.inl L.output))=some .one ∧ h (.inr (.inr R.output))=some .one then .one else .stop) else .keep
private noncomputable def machine : StackProg (K L R) Sym :=
  .seq (CutField.cut (i L R) (t L R) (a L R) D.stop) <|
  .seq (GateOutput.build (l L R) (t L R) (partsL L R)) <|
  .seq (GateOutput.build (r L R) (t L R) (partsR L R)) <|
  .seq (StackFrame.right (StackFrame.left L.prog)) <|
  .seq (StackFrame.right (StackFrame.right R.prog)) (.act (finish L R))

noncomputable def worker : Worker (α × β) where
  K := K L R
  input := i L R
  output := o L R
  distinct := by intro e; cases e
  prog := machine D L R
  test := fun ⟨x,y⟩ => L.test (x,y) && R.test (y,x)
  clock := fun N => L.clock N+R.clock N+40*(N+1)
  mono := by
    intro n m h
    exact Nat.add_le_add (Nat.add_le_add (L.mono h) (R.mono h)) (Nat.mul_le_mul_left 40 (Nat.succ_le_succ h))
  run := by
    rintro ⟨x,y⟩
    let X := Code.code x
    let Y := Code.code y
    let w := X++Y
    let w' := Y++X
    let zeroL := fun _ : L.K => ([] : List Sym)
    let zeroR := fun _ : R.K => ([] : List Sym)
    let ini := banks L R w [] zeroL zeroR
    have cut := CutField.cut_at (i L R) (t L R) (a L R) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
      ini D.stop (D.data x) (D.free x) Y (by change Code.code x++Y=_; rw [D.code]; simp) rfl
    let mid := banks L R Y X zeroL zeroR
    have e : Function.update (Function.update ini (i L R) Y) (a L R) (D.data x++D.stop::ini (a L R))=mid := by
      funext j; rcases j with j|(j|j)
      · cases j <;> first | rfl | change D.data x++[D.stop]=Code.code x; exact (D.code _).symm
      · rfl
      · rfl
    rw [e] at cut
    have ei : ini=fun j => if j=i L R then Code.code (x,y) else [] := by
      funext j; rcases j with j|(j|j); · cases j <;> rfl
      · rfl
      · rfl
    rw [ei] at cut
    obtain ⟨k,hk,packL⟩ := GateOutput.build_exec (l L R) (t L R) (by intro e; cases e) (partsL L R) mid rfl (by
      intro f h; simp [partsL] at h; rcases h with rfl|rfl <;> simp [GateOutput.safe,a,i,l,t])
    have eqL : (partsL L R).flatMap (GateOutput.word mid)=w := by change X++(Y++[])=_; simp [w]
    rw [eqL,show mid (l L R)=[] by rfl,List.append_nil] at packL
    let ls := fun j => if j=L.input then w else []
    let rs := fun j => if j=R.input then w' else []
    let mid' := banks L R Y X ls zeroR
    have ep : Function.update mid (l L R) w=mid' := by
      funext j; rcases j with j|(j|j)
      · rfl
      · by_cases h : j=L.input
        · subst j; simp [mid',banks,ls,l]
        · have ne : Sum.inr (Sum.inl j) ≠ l L R := fun e => h (Sum.inl.inj (Sum.inr.inj e))
          rw [Function.update_of_ne ne]; change []=(if j=_ then w else []); rw [if_neg h]
      · rfl
    rw [ep] at packL
    obtain ⟨k',hk',packR⟩ := GateOutput.build_exec (r L R) (t L R) (by intro e; cases e) (partsR L R) mid' rfl (by
      intro f h; simp [partsR] at h; rcases h with rfl|rfl <;> simp [GateOutput.safe,a,i,r,t])
    have eqR : (partsR L R).flatMap (GateOutput.word mid')=w' := by change Y++(X++[])=_; simp [w']
    rw [eqR,show mid' (r L R)=[] by rfl,List.append_nil] at packR
    have ep' : Function.update mid' (r L R) w'=banks L R Y X ls rs := by
      funext j; rcases j with j|(j|j)
      · rfl
      · rfl
      · by_cases h : j=R.input
        · subst j; simp [banks,rs,r]
        · have ne : Sum.inr (Sum.inr j) ≠ r L R := fun e => h (Sum.inr.inj (Sum.inr.inj e))
          rw [Function.update_of_ne ne]; change []=(if j=_ then w' else []); rw [if_neg h]
    rw [ep'] at packR
    obtain ⟨dstL,nL,runL,outL,hnL⟩ := L.run (x,y)
    obtain ⟨dstR,nR,runR,outR,hnR⟩ := R.run (y,x)
    have leftRun := StackFrame.right_exec (ext Y X) (StackFrame.left_exec rs runL)
    have rightRun := StackFrame.right_exec (ext Y X) (StackFrame.right_exec dstL runR)
    let fin := banks L R Y X dstL dstR
    have last := StackProg.Exec.act (finish L R) fin
    refine ⟨_,_,StackProg.Exec.seq cut (.seq packL (.seq packR (.seq leftRun (.seq rightRun last)))),?_,?_⟩
    · change [if (dstL L.output).head?=some .one ∧ (dstR R.output).head?=some .one then Sym.one else .stop] = [if L.test (x,y) && R.test (y,x) then .one else .stop]
      rw [outL,outR]; cases L.test (x,y) <;> cases R.test (y,x) <;> rfl
    · rw [eqL] at hk; rw [eqR] at hk'
      change k≤6*w.length+4*2+1 at hk
      change k'≤6*w'.length+4*2+1 at hk'
      have size : w'.length=w.length := by simp [w,w',Nat.add_comm]
      change nL≤L.clock w.length at hnL
      change nR≤R.clock w'.length at hnR
      rw [size] at hk' hnR
      have dx : X.length=(D.data x).length+1 := by rw [show X=Code.code x from rfl,D.code]; simp
      have sm : X.length≤w.length := by simp [w]
      change 6*(D.data x).length+8+1+(k+1+(k'+1+(nL+1+(nR+1+1))))≤L.clock w.length+R.clock w.length+40*(w.length+1)
      omega
end VHC.BoundedPredicate.ReversedPair


namespace VHC.RankingCount

/-- In the coverage test the candidate list may repeat a name. A valid ballot
contains each candidate exactly once and contains no outside name. -/
def accepts (C v : List ℕ) : Bool :=
  C.all (fun d => OccurrenceCount.accepts true (v.count d)) &&
  v.all (fun d => OccurrenceCount.accepts false (C.count d))

theorem spec (C v : List ℕ) : accepts C v ↔ IsRanking C.toFinset v := by
  simp only [accepts,OccurrenceCount.accepts,ite_true,ite_false,Bool.true_eq,Bool.false_eq_true,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.count_pos_iff,IsRanking]
  constructor
  · rintro ⟨unique,inside⟩
    constructor
    · apply List.nodup_iff_count.mpr
      intro d
      by_cases h : d∈v
      · exact Nat.le_of_eq (unique d (inside d h))
      · simp [List.count_eq_zero_of_not_mem h]
    · ext d; simp only [List.mem_toFinset]
      exact ⟨inside d,fun hd => List.count_pos_iff.mp (by rw [unique d hd]; decide)⟩
  · rintro ⟨nd,eq⟩
    have same (d : ℕ) : d∈v ↔ d∈C := by
      simpa only [List.mem_toFinset] using (show d∈v.toFinset ↔ d∈C.toFinset by rw [eq])
    refine ⟨fun d hd => ?_,fun d => (same d).1⟩
    have pos := List.count_pos_iff.mpr ((same d).2 hd)
    have le := List.nodup_iff_count.mp nd d
    omega

theorem profile_spec (C : List ℕ) (V : List (List ℕ)) :
    V.all (accepts C) ↔ CompleteVotes C.toFinset V := by
  simp only [List.all_eq_true,spec,CompleteVotes]

end VHC.RankingCount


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


namespace VHC.CompleteVotesCode
open CookPvsNP BoundedPredicate
private def occurrences (single : Bool) : Worker (ℕ × List ℕ) where
  K := OccurrenceCount.K
  input := OccurrenceCount.i
  output := .inl .output
  distinct := by decide
  prog := OccurrenceCount.machine single
  test := fun ⟨x,v⟩ => OccurrenceCount.accepts single (v.count x)
  clock := fun N => 75*(N+1)^2
  mono := by intro n m h; exact Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  run := fun ⟨x,v⟩ => OccurrenceCount.machine_run single x v

private noncomputable def coverage (single : Bool) :=
  All.worker unary ranking (occurrences single)

private noncomputable def ballot :=
  ReversedPair.worker ranking (coverage true) (coverage false)

noncomputable def profile := All.worker ranking ranking ballot

theorem correct (C : List ℕ) (V : List (List ℕ)) : profile.test (C,V) ↔ CompleteVotes C.toFinset V :=
  RankingCount.profile_spec C V

theorem clock (n : ℕ) : profile.clock n≤3100*(n+1)^4 := by
  let M := n+1
  have pos : 0<M := Nat.zero_lt_succ _
  have nM : n≤M := Nat.le_succ _
  have m2 : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have m3 : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have m4 : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
  have cover (single : Bool) : (coverage single).clock n≤348*M^3 := by
    have small : 4*(75*M^2)+30*M+2≤332*M^2 := by omega
    have h := Nat.mul_le_mul small nM
    rw [Nat.mul_assoc,← Nat.pow_succ] at h
    change (4*(75*M^2)+30*M+2)*n≤332*M^3 at h
    change (4*(75*M^2)+30*M+2)*n+8*M+8≤348*M^3
    omega
  have pair : ballot.clock n≤736*M^3 := by
    change (coverage true).clock n+(coverage false).clock n+40*M≤736*M^3
    have := cover true; have := cover false <;> omega
  have step : 4*ballot.clock n+30*M+2≤2976*M^3 := by omega
  have h := Nat.mul_le_mul step nM
  rw [Nat.mul_assoc,← Nat.pow_succ] at h
  change (4*ballot.clock n+30*M+2)*n≤2976*M^4 at h
  change (4*ballot.clock n+30*M+2)*n+8*M+8≤3100*M^4
  omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List (List ℕ), f (Code.code x)=[if profile.test x then .one else .stop]) ∧
    ∀ w, (¬∃ x : List ℕ × List (List ℕ), w=Code.code x) → f w=[] :=
  compile profile 3100 4 clock

theorem in_P : langOf (fun x : List ℕ × List (List ℕ) => CompleteVotes x.1.toFinset x.2) ∈ P Sym :=
  FlagLanguage.in_P _ profile.test (fun ⟨C,V⟩ => correct C V) polytime

end VHC.CompleteVotesCode


namespace VHC.WeakWinnerExists
open CookPvsNP

inductive Outer where | stream | candidates | profile | key | tmp | found
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,candidates,profile,key,tmp,found}
  complete := by intro j; cases j <;> simp
private abbrev W := WeakCondorcetCode.K
private instance : DecidableEq W := inferInstance
private instance : Fintype W := inferInstance
abbrev K := Outer ⊕ W
private abbrev i : K := .inl stream
private abbrev c : K := .inl candidates
private abbrev v : K := .inl profile
private abbrev u : K := .inl key
private abbrev t : K := .inl tmp
private abbrev o : K := .inl found
private abbrev arg : K := .inr WeakCondorcetCode.input
private abbrev flag : K := .inr WeakCondorcetCode.output
private def bank (xs C V d : List Sym) (yes : Bool) : Outer → List Sym
  | .stream => xs | .candidates => C | .profile => V | .key => d | .tmp => []
  | .found => if yes then [.one] else []
private def st (xs C V d : List Sym) (yes : Bool) : K → List Sym := Sum.elim (bank xs C V d yes) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field u,.field c,.field v]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=o ∧ h flag=some .one ∧ h o=none then .push .one else .keep
private noncomputable def work : StackProg W Sym :=
  .seq WeakCondorcetCode.machine (StackReset.reset WeakCondorcetCode.output)
private noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <| .seq (GateOutput.build arg t parts) <|
  .seq (StackFrame.right work) <| .seq (.act collect) (transferProg u (fun _ => false))

private theorem one (d : ℕ) (C : List ℕ) (V : List (List ℕ)) (tail : List Sym) (yes : Bool) :
    let w := Code.code (d,C,V)
    ∃ n ≤ 26100*(w.length+1)^4, step.Exec
      (st (.cons :: (Code.code d ++ tail)) (Code.code C) (Code.code V) [] yes)
      (st tail (Code.code C) (Code.code V) [] (yes || WeakCondorcetCode.accepts d C V)) n := by
  intro w
  let M := w.length+1
  let ctx := fun a k => st a (Code.code C) (Code.code V) k yes
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have e : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [e] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨k,hk,push⟩ := GateOutput.build_exec arg t (by decide) parts mid rfl (by
    intro x hx; simp [parts] at hx; rcases hx with rfl|rfl|rfl <;> simp [GateOutput.safe,arg,t,u,c,v])
  have pack : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code d ++ (Code.code C ++ (Code.code V ++ []))=_; simp [w,Code.code]
  rw [pack,show mid arg=[] by rfl,List.append_nil] at push
  let inner := fun z : W => if z=WeakCondorcetCode.input then w else []
  let outer := bank tail (Code.code C) (Code.code V) (Code.code d) yes
  have ep : Function.update mid arg w = Sum.elim outer inner := by
    funext j; rcases j with j|j
    · rfl
    · by_cases h : j=WeakCondorcetCode.input
      · subst j; simp [arg,inner]
      · have ne : Sum.inr j ≠ arg := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; change []=(if j=_ then w else []); rw [if_neg h]
  rw [ep] at push
  obtain ⟨dst,n,run,out,hn⟩ := WeakCondorcetCode.machine_run d C V
  obtain ⟨r,hr,reset⟩ := StackReset.exec_then_reset WeakCondorcetCode.output run M (by
    intro j _; change (if j=WeakCondorcetCode.input then w else []).length≤M; split <;> simp [M])
  rw [out] at reset
  have sub := StackFrame.right_exec outer reset
  let ok := WeakCondorcetCode.accepts d C V
  let s := Sum.elim outer (StackReset.saved WeakCondorcetCode.output [if ok then Sym.one else .stop])
  let post := st tail (Code.code C) (Code.code V) (Code.code d) (yes || ok)
  have act : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s=post := by
      funext j; rcases j with j|j
      · cases j <;> cases yes <;> cases h : ok <;> simp [s,post,st,outer,bank,ok,collect,o,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,← h]
      · by_cases h : j=WeakCondorcetCode.output
        · subst j; rfl
        · have ne : (Sum.inr j : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg ne,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakCondorcetCode.output _ j=[]; exact if_neg h
    rw [← eq]; exact .act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have e' : transferStore u (fun _ => false) post = st tail (Code.code C) (Code.code V) [] (yes || ok) := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [e'] at clear
  refine ⟨_,?_,StackProg.Exec.seq pop (.seq cut (.seq push (.seq sub (.seq act clear))))⟩
  rw [pack] at hk
  change k≤6*w.length+4*3+1 at hk
  have dl : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have sm : (Code.code d).length≤w.length := by change _≤(Code.code d++(Code.code C++Code.code V)).length; simp
  have mono : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
  change n≤6500*M^4 at hn
  change 1+1+(6*dd.length+8+1+(k+1+(r+1+(1+1+(3*(Code.code d).length+1)))))≤26100*M^4
  dsimp only [M] at * <;> omega

private def live (h : K → Option Sym) := decide (h i=some Sym.cons)
private noncomputable def loop : StackProg K Sym := .loop live step
private def accepts (C : List ℕ) (V : List (List ℕ)) (d : ℕ) := WeakCondorcetCode.accepts d C V

private theorem run (C : List ℕ) (V : List (List ℕ)) (xs : List ℕ) (yes : Bool) (M : ℕ)
    (hw : ∀ d∈xs, (Code.code (d,C,V)).length+1≤M) :
    ∃ n ≤ (26100*M^4+2)*xs.length+1, loop.Exec
      (st (Code.code xs) (Code.code C) (Code.code V) [] yes)
      (st [.nil] (Code.code C) (Code.code V) [] (yes || xs.any (accepts C V))) n := by
  induction xs generalizing yes with
  | nil => exact ⟨1,by simp,by simpa [loop,Code.code] using (StackProg.Exec.loopFalse (test := live)
      (p := step) (s := st [.nil] (Code.code C) (Code.code V) [] yes) (by rfl))⟩
  | cons d ds ih =>
    have eq : Code.code (d::ds)=Sym.cons :: (Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one d C V (Code.code ds) yes
    obtain ⟨n,hn,rest⟩ := ih (yes || accepts C V d) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have l := StackProg.Exec.loopTrue (test := live) (by rfl) row rest
    have bound := hk.trans (Nat.mul_le_mul_left 26100 (Nat.pow_le_pow_left (hw d (by simp)) 4))
    exact ⟨1+k+1+n,by simp only [List.length_cons,Nat.mul_succ] <;> omega,by simpa [loop,eq,Bool.or_assoc,accepts] using l⟩

private def finish (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o ∧ h o=none then .push .stop else .keep
private noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut v t c .nil) <| .seq (copyProg c i t) <| .seq loop (.act finish)

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List (List ℕ), f (Code.code x)=[if x.1.any (accepts x.1 x.2) then .one else .stop]) ∧
    ∀ w, (¬∃ x : List ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes v o (by decide) machine _ 830000 5
  rintro ⟨C,V⟩
  let w := Code.code (C,V)
  let M := w.length+1
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let ini := st [] [] w [] false
  have cut := CutField.cut_at v t c (by decide) (by decide) (by decide) ini .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let mid := st [] cs vs [] false
  have eq : Function.update (Function.update ini v vs) c (ds++ .nil :: ini c)=mid := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [eq] at cut
  have ei : ini = fun j => if j=v then w else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ei] at cut
  have cp := stack_copy c i t (by decide) (by decide) (by decide) mid rfl
  let base := st cs cs vs [] false
  have e' : Function.update mid i (mid c++mid i)=base := by
    funext j; rcases j with j|j; · cases j <;> simp [mid,base,st,bank,c,i]
    rfl
  rw [e'] at cp
  have len (ls : List ℕ) : ls.length≤(Code.code ls).length ∧ ∀ d∈ls, (Code.code d).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have eq : Code.code (a::as)=Sym.cons::(Code.code a++Code.code as) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=cs.length+vs.length+1 := by change (cs++vs).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,rows⟩ := run C V C false (2*M) (by
    intro d hd; have sm := (len C).2 d hd; change _≤cs.length at sm
    change (Code.code d++(cs++vs)).length+1≤2*M; simp only [List.length_append] <;> omega)
  let yes := C.any (accepts C V)
  let fin := st [.nil] cs vs [] yes
  have last := StackProg.Exec.act finish fin
  simp only [Bool.false_or] at rows
  refine ⟨_,_,StackProg.Exec.seq cut (.seq cp (.seq rows last)),?_,?_⟩
  · change (if o=o ∧ (fin o).head?=none then StackAct.push Sym.stop else .keep).apply (fin o) = _
    change _ = [if yes then Sym.one else .stop]
    cases e : yes <;> simp [fin,st,bank,o,e,StackAct.apply]
  · have dslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have bound := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show C.length≤M by have := (len C).1; change _≤cs.length at this <;> omega)) 1)
    rw [show (26100*(2*M)^4+2)*M=417600*M^5+2*M by rw [Nat.mul_pow,Nat.add_mul,← Nat.mul_assoc,Nat.mul_assoc 417600,← Nat.pow_succ]] at bound
    have mono : M≤M^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤5)
    change 6*ds.length+8+1+(6*cs.length+3+1+(n+1+1))≤830000*M^5
    omega

theorem in_P : langOf (fun x : List ℕ × List (List ℕ) =>
    ∃ d∈x.1, WeakCondorcet x.1.toFinset x.2 d) ∈ P Sym := by
  apply FlagLanguage.in_P _ (fun x => x.1.any (accepts x.1 x.2)) _ polytime
  intro x
  simp only [List.any_eq_true,accepts,WeakCondorcetCode.accepts_iff]
end VHC.WeakWinnerExists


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


namespace VHC.YoungControl.Verifier
open CookPvsNP CheckCircuit CheckBool
variable {B δ : Type} [Fintype B] {enc : δ → List B}

theorem count {V : δ → Profile} (v : Typed enc V) : Typed enc (fun s => (V s).length) := by
  obtain ⟨f,hf,yes,_⟩ := ProfileCount.polytime true false
  apply applyCode (out := fun x : Profile × Profile => Code.code x.1.length) (pair v v)
  exact ⟨f,hf,fun x => by simpa using yes x⟩

theorem member {p : δ → ℕ} {C : δ → List ℕ} (pp : Typed enc p) (cc : Typed enc C) : Flag enc (fun s => decide (p s∈C s)) := by
  have h : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × List ℕ, f (Code.code x)=[if OccurrenceCount.accepts false (x.2.count x.1) then .one else .stop]) ∧
      ∀ w, (¬∃ x : ℕ × List ℕ, w=Code.code x) → f w=[] :=
    StackGuard.compile_codes OccurrenceCount.i (.inl .output) (by decide) (OccurrenceCount.machine false)
      _ 75 2 (fun ⟨d,L⟩ => OccurrenceCount.machine_run false d L)
  obtain ⟨f,hf,yes,_⟩ := h
  apply applyCode (out := fun x : ℕ × List ℕ => bit (decide (x.1∈x.2))) (pair pp cc)
  exact ⟨f,hf,fun x => by simpa [OccurrenceCount.accepts,List.count_pos_iff,bit] using yes x⟩

theorem completeVotes {C : δ → List ℕ} {V : δ → Profile} (c : Typed enc C) (v : Typed enc V) :
    Flag enc (fun s => complete (C s) (V s)) := by
  obtain ⟨f,hf,yes,_⟩ := CompleteVotesCode.polytime
  apply applyCode (out := fun x : List ℕ × Profile => bit (complete x.1 x.2)) (pair c v)
  refine ⟨f,hf,fun ⟨C,V⟩ => ?_⟩
  have eq : CompleteVotesCode.profile.test (C,V)=complete C V := Bool.eq_iff_iff.mpr
    ((CompleteVotesCode.correct C V).trans (complete_spec C V).symm)
  simpa only [bit,eq] using yes (C,V)

theorem sublist {V P : δ → Profile} (v : Typed enc V) (p : Typed enc P) : Flag enc (fun s => decide ((V s).Sublist (P s))) := by
  obtain ⟨f,hf,yes,_⟩ := ProfileSublist.polytime
  apply applyCode (out := fun x : Profile × Profile => bit (decide (x.1.Sublist x.2))) (pair v p)
  exact ⟨f,hf,fun x => by simpa [bit] using yes x⟩

theorem weak {p : δ → ℕ} {C : δ → List ℕ} {V : δ → Profile} (pp : Typed enc p) (cc : Typed enc C) (vv : Typed enc V) :
    Flag enc (fun s => WeakCondorcetCode.accepts (p s) (C s) (V s)) := by
  obtain ⟨f,hf,yes,_⟩ := WeakCondorcetCode.polytime
  exact applyCode (out := fun x : ℕ × List ℕ × Profile => bit (WeakCondorcetCode.accepts x.1 x.2.1 x.2.2))
    (pair pp (pair cc vv)) ⟨f,hf,yes⟩

theorem someWeak {C : δ → List ℕ} {V : δ → Profile} (c : Typed enc C) (v : Typed enc V) :
    Flag enc (fun s => (C s).any (fun d => WeakCondorcetCode.accepts d (C s) (V s))) := by
  obtain ⟨f,hf,yes,_⟩ := WeakWinnerExists.polytime
  exact applyCode (out := fun x : List ℕ × Profile => bit (x.1.any (fun d => WeakCondorcetCode.accepts d x.1 x.2)))
    (pair c v) ⟨f,hf,yes⟩

def legal (f : Fields) (A W : Profile) : Bool :=
  f.valid && decide (A.Sublist f.pool) && f.budget A.length && decide (W.Sublist (f.fixed++A)) &&
    WeakCondorcetCode.accepts f.preferred f.candidates W

structure Circuit {X : Type} [Code X] (fields : X → Fields) : Prop where
  build : ∀ {δ : Type} {enc : δ → List CertificateWords.A} {x : δ → X} {A W Z : δ → Profile},
    Typed enc x → Typed enc A → Typed enc W → Typed enc Z →
    Flag enc (fun s => legal (fields (x s)) (A s) (W s)) ∧
    Flag enc (fun s => let f := fields (x s); beats f.candidates (f.fixed++A s) (W s) (Z s))

private theorem core {X : Type} {fields : X → Fields} {x : δ → X} {A W Z : δ → Profile}
    (a : Typed enc A) (w : Typed enc W) (z : Typed enc Z)
    (c : Typed enc (fun s => (fields (x s)).candidates)) (p : Typed enc (fun s => (fields (x s)).preferred))
    (pool : Typed enc (fun s => (fields (x s)).pool)) (post : Typed enc (fun s => (fields (x s)).fixed++A s))
    (ok : Flag enc (fun s => (fields (x s)).valid)) (budget : Flag enc (fun s => (fields (x s)).budget (A s).length)) :
    Flag enc (fun s => legal (fields (x s)) (A s) (W s)) ∧
    Flag enc (fun s => let f := fields (x s); beats f.candidates (f.fixed++A s) (W s) (Z s)) := by
  constructor
  · exact both (both (both (both ok (sublist a pool)) budget) (sublist w post)) (weak p c w)
  · have larger := neg (CheckCircuit.le (count z) (count w))
    have eq (l k : ℕ) : (!(decide (l≤k)))=decide (k<l) := by by_cases h : l≤k <;> simp [h,Nat.not_lt.mpr,Nat.lt_of_not_ge]
    simp only [eq] at larger
    exact both (both larger (sublist z post)) (someWeak c z)

theorem addCircuit : Circuit addFields where
  build := by
    intro δ enc x A W Z xx a w z
    let cs := CheckCircuit.fst xx
    let vv := CheckCircuit.fst (CheckCircuit.snd xx)
    let uu := CheckCircuit.fst (CheckCircuit.snd (CheckCircuit.snd xx))
    let kp := CheckCircuit.snd (CheckCircuit.snd (CheckCircuit.snd xx))
    let k := CheckCircuit.fst kp
    let p := CheckCircuit.snd kp
    exact core (fields := addFields) (x := x) a w z cs p uu (join vv a)
      (both (member p cs) (completeVotes cs (join vv uu))) (CheckCircuit.le (count a) k)

theorem delCircuit : Circuit delFields where
  build := by
    intro δ enc x A W Z xx a w z
    let cs := CheckCircuit.fst xx
    let vv := CheckCircuit.fst (CheckCircuit.snd xx)
    let kp := CheckCircuit.snd (CheckCircuit.snd xx)
    let k := CheckCircuit.fst kp
    let p := CheckCircuit.snd kp
    exact core (fields := delFields) (x := x) a w z cs p vv a
      (both (member p cs) (completeVotes cs vv)) (CheckCircuit.le (count vv) (plus (count a) k))

end VHC.YoungControl.Verifier


namespace VHC.VCMAWord.Checks
open CheckCircuit ListPrimitives GraphProduct ListTransforms VCMAWord
variable {B δ : Type} [Fintype B] {enc : δ → List B}
private theorem num {w : δ → List Sym} (h : Word enc w) (n : ℕ) : Typed enc (fun _ => n) := constOn h (Code.code n)
private theorem unary {u : δ → ℕ} (h : Typed enc u) : Typed enc (fun x => List.replicate (u x) 0) := by
  have r := UnaryRange.range (num h 0) h
  have v := mapList (fun (_ : ℕ) => (0 : ℕ)) (num (source ℕ) 0) r
  simpa only [List.map_const',List.length_range'] using v
private theorem concat {α β : Type} [Code α] [Code β] [CodeScan.HasReader α] [CodeScan.HasReader β] [Inhabited α]
    (f : α → List β) (h : Arrow α (List β) f) {xs : δ → List α} (l : Typed enc xs) :
    Typed enc (fun x => (xs x).flatMap f) := by
  let z := source (ℕ × α)
  exact flat (fun (_ : ℕ) a => f a) (applyCode (out := fun a => Code.code (f a)) (CheckCircuit.snd z) h) (num l 0) l
private theorem prepend {α : Type} [Code α] {a : δ → α} {l : δ → List α} (ha : Typed enc a) (hl : Typed enc l) :
    Typed enc (fun s => a s :: l s) := join (UnaryRange.singleton ha) hl
private theorem litCode : Arrow RawLit (List ℕ) spelling := by
  let l := source RawLit
  let k := CheckCircuit.fst l
  let b := CheckCircuit.snd (CheckCircuit.snd l)
  have pol := choose (eql b (num l 0)) (num l 3) (num l 2)
  have var := choose (eql k (num l 0)) (num l 4) (num l 5)
  change Typed (Code.code : RawLit → List Sym) (fun x => spelling x)
  simpa only [spelling,decide_eq_true_eq,id_eq] using
    prepend pol (prepend var (unary (CheckCircuit.fst (CheckCircuit.snd l))))
theorem renderMachine : Arrow Formula (List ℕ) render := by
  let src := source Formula
  let sep := UnaryRange.singleton (num src 1)
  let t := source Term
  have block := join (concat spelling litCode t) (UnaryRange.singleton (num t 6))
  have body := concat (fun l => l.flatMap spelling ++ [6]) block (CheckCircuit.snd (CheckCircuit.snd src))
  exact join (join (join (join (unary (CheckCircuit.fst src)) sep)
    (unary (CheckCircuit.fst (CheckCircuit.snd src)))) sep) body

private theorem allWith {α β : Type} [Code α] [Code β] [CodeScan.HasReader α] [CodeScan.HasReader β] [Inhabited β]
    (p : α → β → Bool) (h : Flag (Code.code : α × β → List Sym) (fun z => p z.1 z.2))
    {ctx : δ → α} {xs : δ → List β} (c : Typed enc ctx) (l : Typed enc xs) :
    Flag enc (fun x => (xs x).all (p (ctx x))) := by
  have f := filterWith (fun a b => !(p a b)) (neg h) c l
  have test := neg (nonempty f)
  have eq (a : α) (t : List β) : (t.filter (fun b => !(p a b))).isEmpty=t.all (p a) := by
    induction t with
    | nil => rfl
    | cons b t ih => cases val : p a b <;> simp [List.filter_cons,val,ih]
  simpa only [Bool.not_not,eq] using test

private theorem ltFlag {a b : δ → ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Flag enc (fun x => decide (a x < b x)) := by
  simpa only [←decide_not,Nat.not_le] using neg (le hb ha)
private theorem literalFlag : Flag (Code.code : (ℕ × ℕ) × RawLit → List Sym) (fun z => litOK z.1.1 z.1.2 z.2) := by
  let s := source ((ℕ × ℕ) × RawLit)
  let nm := CheckCircuit.fst s
  let l := CheckCircuit.snd s
  let k := CheckCircuit.fst l
  let idx := CheckCircuit.fst (CheckCircuit.snd l)
  let pol := CheckCircuit.snd (CheckCircuit.snd l)
  exact both (any (both (eql k (num s 0)) (ltFlag idx (CheckCircuit.fst nm)))
    (both (eql k (num s 1)) (ltFlag idx (CheckCircuit.snd nm)))) (le pol (num s 1))
theorem validMachine : Flag (Code.code : Formula → List Sym) formulaOK := by
  let s := source Formula
  let z := source ((ℕ × ℕ) × Term)
  have termValid := allWith (fun (p : ℕ × ℕ) => litOK p.1 p.2) literalFlag (CheckCircuit.fst z) (CheckCircuit.snd z)
  exact allWith (fun (p : ℕ × ℕ) (t : Term) => t.all (litOK p.1 p.2)) termValid
    (pair (CheckCircuit.fst s) (CheckCircuit.fst (CheckCircuit.snd s))) (CheckCircuit.snd (CheckCircuit.snd s))
theorem same {a b : δ → List ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Flag enc (fun x => decide (a x=b x)) := by
  have test := YoungControl.Verifier.sublist (UnaryRange.singleton ha) (UnaryRange.singleton hb)
  have eq (u v : List ℕ) : [u].Sublist [v] ↔ u=v := by simp
  simpa only [eq] using test
end VHC.VCMAWord.Checks


namespace VHC.DnfGraphWords.Machines
open CheckCircuit ListPrimitives GraphProduct ListTransforms VCMAWord UnaryRange
variable {B δ : Type} [Fintype B] {enc : δ → List B}

private theorem num {h : δ → List Sym} (code : Word enc h) (k : ℕ) : Typed enc (fun _ => k) := constOn code (Code.code k)
private theorem seqRange {n : δ → ℕ} (h : Typed enc n) : Typed enc (fun s => List.range (n s)) := by
  simpa only [List.range_eq_range'] using UnaryRange.range (num h 0) h
private theorem code {s : δ → Desc} (h : Typed enc s) : Typed enc (fun z => stateCode (s z)) := by
  let a := CheckCircuit.snd h
  let b := CheckCircuit.snd a
  let c := CheckCircuit.snd b
  exact UnaryPair.pairNat (CheckCircuit.fst h) (UnaryPair.pairNat (CheckCircuit.fst a)
    (UnaryPair.pairNat (CheckCircuit.fst b) (UnaryPair.pairNat (CheckCircuit.fst c) (CheckCircuit.snd c))))
private theorem pnode {i b : δ → ℕ} (hi : Typed enc i) (hb : Typed enc b) : Typed enc (fun s => pin (i s) (b s)) :=
  pair (num hi 0) (pair hi (pair hb (pair (num hi 0) (num hi 0))))
private theorem fnode {i j k : δ → ℕ} (hi : Typed enc i) (hj : Typed enc j) (hk : Typed enc k) :
    Typed enc (fun s => fill (i s) (j s) (k s)) := pair (num hi 3) (pair hi (pair hj (pair hk (num hi 0))))
private theorem onode {i : δ → ℕ} {l : δ → RawLit} (hi : Typed enc i) (hl : Typed enc l) :
    Typed enc (fun s => occ (i s) (l s)) := pair (num hi 2) (pair hi hl)
private def fills (N T i : ℕ) := (List.range (N+1)).flatMap (fun j => (List.range T).map (fill i j))
private theorem fillRows {n t i : δ → ℕ} (hn : Typed enc n) (ht : Typed enc t) (hi : Typed enc i) :
    Typed enc (fun s => fills (n s) (t s) (i s)) := by
  let z := source ((ℕ × ℕ) × ℕ)
  let work := fnode (CheckCircuit.fst (CheckCircuit.fst z)) (CheckCircuit.snd (CheckCircuit.fst z)) (CheckCircuit.snd z)
  let ctx := CheckCircuit.fst z
  have row := mapWith (fun (ij : ℕ × ℕ) k => fill ij.1 ij.2 k) work
    (pair (CheckCircuit.fst ctx) (CheckCircuit.snd z)) (seqRange (CheckCircuit.snd ctx))
  exact flat (fun (it : ℕ × ℕ) j => (List.range it.2).map (fill it.1 j)) row (pair hi ht)
    (seqRange (plus hn (num hn 1)))
private theorem vertexList : Arrow Formula (List Desc) vertices := by
  let x := source Formula
  let n := CheckCircuit.fst x
  let ts := CheckCircuit.snd (CheckCircuit.snd x)
  let len := IndexedLists.length ts
  let sr := seqRange n
  let ii := source (ℕ × ℕ)
  let i := CheckCircuit.snd ii
  let pins := flat (fun (_ i : ℕ) => [pin i 0,pin i 1])
    (join (singleton (pnode i (num i 0))) (singleton (pnode i (num i 1)))) (num n 0) sr
  let ctx := source (Terms × ℕ)
  let idx := CheckCircuit.snd ctx
  let l := IndexedLists.getD (CheckCircuit.fst ctx) idx []
  let z := source (ℕ × RawLit)
  let occurrences := flat (fun (ts : Terms) a => (ts.getD a []).map (occ a))
    (mapWith occ (onode (CheckCircuit.fst z) (CheckCircuit.snd z)) idx l) ts (seqRange len)
  let y := source ((ℕ × ℕ) × ℕ)
  let replicas := flat (fun (nt : ℕ × ℕ) j => fills nt.1 nt.2 j)
    (fillRows (CheckCircuit.fst (CheckCircuit.fst y)) (CheckCircuit.snd (CheckCircuit.fst y)) (CheckCircuit.snd y))
    (pair n (plus n len)) sr
  exact join (join (join pins (constOn x (Code.code [anchor 0,anchor 1]))) occurrences) replicas

private theorem iffFlag {p u v : δ → Bool} (c : Flag enc p) (x : Flag enc u) (y : Flag enc v) :
    Flag enc (fun s => if p s then u s else v s) := by
  convert UnaryPair.chooseWord c x y using 2 with s
  cases e : p s <;> simp [e]
private theorem negEq {a b : δ → ℕ} (x : Typed enc a) (y : Typed enc b) :
    Flag enc (fun s => decide (a s ≠ b s)) := by simpa only [decide_not] using neg (eql x y)
private theorem pinCode {p a : δ → Desc} (pp : Typed enc p) (aa : Typed enc a) :
    Flag enc (fun s => pinLit (p s) (a s)) := by
  let p1 := CheckCircuit.snd pp
  let a2 := CheckCircuit.snd (CheckCircuit.snd aa)
  let a3 := CheckCircuit.snd a2
  exact neg (both (both (eql (CheckCircuit.fst a2) (num aa 0)) (eql (CheckCircuit.fst a3) (CheckCircuit.fst p1)))
    (eql (CheckCircuit.snd a3) (CheckCircuit.fst (CheckCircuit.snd p1))))
private theorem litCode {a b : δ → Desc} (aa : Typed enc a) (bb : Typed enc b) :
    Flag enc (fun s => literals (a s) (b s)) := by
  let a1 := CheckCircuit.snd aa
  let b1 := CheckCircuit.snd bb
  let a2 := CheckCircuit.snd a1
  let b2 := CheckCircuit.snd b1
  let a3 := CheckCircuit.snd a2
  let b3 := CheckCircuit.snd b2
  exact both (negEq (CheckCircuit.fst a1) (CheckCircuit.fst b1)) (neg
    (both (both (both (eql (CheckCircuit.fst a2) (num aa 1)) (eql (CheckCircuit.fst b2) (num bb 1)))
    (eql (CheckCircuit.fst a3) (CheckCircuit.fst b3))) (negEq (CheckCircuit.snd a3) (CheckCircuit.snd b3))))
private theorem arcCode : Flag (Code.code : Desc × Desc → List Sym) (fun z => arc z.1 z.2) := by
  let z := source (Desc × Desc)
  let a := CheckCircuit.fst z
  let b := CheckCircuit.snd z
  let tagA := CheckCircuit.fst a
  let tagB := CheckCircuit.fst b
  let a1 := CheckCircuit.snd a
  let b1 := CheckCircuit.snd b
  let indexEq := eql (CheckCircuit.fst a1) (CheckCircuit.fst b1)
  let subEq := eql (CheckCircuit.fst (CheckCircuit.snd a1)) (CheckCircuit.fst (CheckCircuit.snd b1))
  let fa := fun k => eql tagA (num z k)
  let fb := fun k => eql tagB (num z k)
  have tt : Flag (Code.code : Desc × Desc → List Sym) (fun _ => true) := constOn z (bit true)
  have rest := iffFlag (fa 2) (iffFlag (fb 2) (litCode a b) (iffFlag (fb 0) (pinCode b a) tt))
    (iffFlag (both (fa 0) (fb 2)) (pinCode a b) tt)
  have ad := iffFlag (fa 3) (iffFlag (fb 3) (both indexEq subEq) (both (fb 0) indexEq))
    (iffFlag (fb 3) (both (fa 0) indexEq) rest)
  simpa only [arc,adjacent,decide_eq_true_eq,id_eq] using both (negEq (code a) (code b)) ad

private theorem pairs {v : δ → List Desc} (vv : Typed enc v) :
    Typed enc (fun s => (v s).product (v s)) := by
  let z := source (List Desc × Desc)
  let w := source (Desc × Desc)
  let row := mapWith (fun (x y : Desc) => (x,y)) w (CheckCircuit.snd z) (CheckCircuit.fst z)
  exact flat (fun (l : List Desc) a => l.map (Prod.mk a)) row vv vv

theorem machine : Arrow Formula Instance graph := by
  let x := source Formula
  let z := source (Desc × Desc)
  let e := source (ℕ × (Desc × Desc))
  have worker := applyCode (out := fun x : Desc × Desc => bit (arc x.1 x.2)) (CheckCircuit.snd e) arcCode
  have filtered := filterWith (fun (_ : ℕ) (ab : Desc × Desc) => arc ab.1 ab.2) worker (num x 0) (pairs vertexList)
  have es := mapList (fun p : Desc × Desc => (stateCode p.1,stateCode p.2))
    (pair (code (CheckCircuit.fst z)) (code (CheckCircuit.snd z))) filtered
  let n := CheckCircuit.fst x
  let m := IndexedLists.length (CheckCircuit.snd (CheckCircuit.snd x))
  exact pair (mapList stateCode (code (source Desc)) vertexList) (pair es (pair n (plus (plus n m) (num x 1))))
end VHC.DnfGraphWords.Machines


namespace VHC.DodgsonConstruction.Machines
abbrev Names := List ℕ
open CookPvsNP VCMAWord CheckCircuit GraphProduct ListTransforms ListPrimitives
variable {B δ : Type} [Fintype B] {enc : δ → List B}
theorem num {h : δ → List Sym} (w : Word enc h) (k : ℕ) : Typed enc (fun _ => k) := constOn w _
theorem rng {n : δ → ℕ} (h : Typed enc n) : Typed enc (fun s => List.range (n s)) := by
  simpa only [List.range_eq_range'] using UnaryRange.range (num h 0) h
theorem idName (t : ℕ) {i j : δ → ℕ} (a : Typed enc i) (b : Typed enc j) :
    Typed enc (fun s => name t (i s) (j s)) := UnaryPair.pairNat (num a t) (UnaryPair.pairNat a b)
theorem tag (t : ℕ) {i : δ → ℕ} (a : Typed enc i) : Typed enc (fun s => name t (i s) 0) := idName t a (num a 0)
theorem labelList (t : ℕ) {l : δ → List ℕ} (ll : Typed enc l) :
    Typed enc (fun s => (l s).map (fun i => name t i 0)) := mapList _ (tag t (source ℕ)) ll
theorem two {α : Type} [Code α] {a b : δ → α} (A : Typed enc a) (B : Typed enc b) :
    Typed enc (fun s => [a s,b s]) := join (UnaryRange.singleton A) (UnaryRange.singleton B)
theorem applyMap {α β : Type} [Code α] [Code β] {f : α → β} {x : δ → α} (a : Typed enc x) (m : Arrow α β f) :
    Typed enc (fun s => f (x s)) := applyCode (out:=fun z => Code.code (f z)) a m
theorem concat {α β : Type} [Code α] [Code β] [CodeScan.HasReader α] [CodeScan.HasReader β] [Inhabited α]
    (f : α → List β) (h : Arrow α (List β) f) {xs : δ → List α} (l : Typed enc xs) :
    Typed enc (fun x => (xs x).flatMap f) := by
  let z := source (ℕ × α)
  exact flat (fun (_ : ℕ) a => f a) (applyCode (out := fun a => Code.code (f a)) (CheckCircuit.snd z) h) (num l 0) l
theorem occCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => occs (x s)) := by
  let z := source (Terms × ℕ)
  let v := CheckCircuit.fst z
  let i := CheckCircuit.snd z
  let t := IndexedLists.getD v i []
  let row := mapWith (fun (a b : ℕ) => (a,b)) (source I) i (rng (IndexedLists.length t))
  let terms := CheckCircuit.snd (CheckCircuit.snd X)
  exact flat (fun (ts : Terms) i => (List.range (ts.getD i []).length).map (fun j => (i,j))) row terms (rng (IndexedLists.length terms))
theorem rawCode {x : δ → Formula} {o : δ → I} (X : Typed enc x) (O : Typed enc o) :
    Typed enc (fun s => raw (x s) (o s)) :=
  IndexedLists.getD (IndexedLists.getD (CheckCircuit.snd (CheckCircuit.snd X)) (CheckCircuit.fst O) []) (CheckCircuit.snd O) _
theorem yCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => yOcc (x s)) := by
  let z := source (Formula × I)
  let l := rawCode (CheckCircuit.fst z) (CheckCircuit.snd z)
  exact filterWith (fun (x : Formula) o => decide ((raw x o).1=1)) (eql (CheckCircuit.fst l) (num z 1)) X (occCode X)
theorem copyCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => copies (x s)) := by
  let n := CheckCircuit.fst X
  have count :=  plus (plus (plus n n) n) (num n 1)
  convert count using 2 with s
  simp only [copies] <;> omega
theorem blockCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => blockers (x s)) := by
  let i := source ℕ
  exact concat (fun a => [blocker a 0,blocker a 1]) (two (idName 2 i (num i 0)) (idName 2 i (num i 1))) (rng (CheckCircuit.fst X))
theorem gateCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => gates (x s)) := by
  let z := source (ℕ × ℕ)
  let row := mapWith (fun (v j : ℕ) => gate v j) (idName 3 (CheckCircuit.fst z) (CheckCircuit.snd z)) (CheckCircuit.snd z) (rng (CheckCircuit.fst z))
  exact flat (fun (n i : ℕ) => (List.range n).map (gate i)) row (copyCode X) (rng (CheckCircuit.fst X))
theorem refCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => refs (x s)) :=
  labelList 9 (rng (plus (CheckCircuit.fst X) (num X 1)))
theorem coreCode {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => coreQ (x s)) := by
  let z := source I
  let tokens := mapList token (idName 5 (CheckCircuit.fst z) (CheckCircuit.snd z)) (yCode X)
  let m := CheckCircuit.snd X
  exact join (join (labelList 4 (rng (IndexedLists.length (CheckCircuit.snd m)))) tokens) (labelList 6 (rng (CheckCircuit.fst m)))
theorem fillPC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => fillsP (x s)) :=
  labelList 7 (rng (plus (plus (IndexedLists.length (coreCode X)) (IndexedLists.length (refCode X))) (num X 2)))
theorem fillQC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => fillsQ (x s)) :=
  labelList 8 (rng (plus (IndexedLists.length (gateCode X)) (num X 1)))
theorem targPC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => targetsP (x s)) := join (gateCode X) (fillPC X)
theorem targQC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => targetsQ (x s)) := join (coreCode X) (fillQC X)
theorem boundC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => bound (x s)) := plus (IndexedLists.length (targPC X)) (num X 1)
theorem bankC {x : δ → Formula} {j : δ → ℕ} (X : Typed enc x) (J : Typed enc j) :
    Typed enc (fun s => bank (x s) (j s)) := by
  let z := source (ℕ × ℕ)
  exact mapWith guard (idName 10 (CheckCircuit.fst z) (CheckCircuit.snd z)) J
    (rng (plus (plus (boundC X) (CheckCircuit.fst X)) (num X 4)))
theorem ordinaryC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => ordinary (x s)) := by
  let z := source (Formula × ℕ)
  have banks := flat bank (bankC (CheckCircuit.fst z) (CheckCircuit.snd z)) X (rng (num X 4))
  exact join (join (join (blockCode X) (targPC X)) (targQC X)) banks
theorem baseC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => base (x s)) := by
  let front := join (join (join (join (bankC X (num X 0)) (UnaryRange.singleton (num X p))) (bankC X (num X 1))) (UnaryRange.singleton (num X q))) (bankC X (num X 2))
  exact join (join (join (join (join front (refCode X)) (blockCode X)) (targPC X)) (targQC X)) (bankC X (num X 3))
end VHC.DodgsonConstruction.Machines


namespace VHC.DodgsonConstruction.Machines
open CookPvsNP VCMAWord CheckCircuit GraphProduct ListTransforms ListPrimitives
variable {B δ : Type} [Fintype B] {enc : δ → List B}
private theorem occMenu {x : δ → Formula} {o : δ → I} (X : Typed enc x) (O : Typed enc o) :
    Typed enc (fun s => occurrenceMenu (x s) (o s)) := by
  let l := rawCode X O
  let j := CheckCircuit.snd l
  let t := CheckCircuit.fst O
  let token := idName 5 t (CheckCircuit.snd O)
  let bl := idName 2 (CheckCircuit.fst j) (CheckCircuit.snd j)
  let data := two (choose (eql (CheckCircuit.fst l) (num X 0)) bl token) (tag 4 t)
  convert data using 2 with s; simp only [occurrenceMenu,decide_eq_true_eq]; rfl
private theorem varMenu {x : δ → Formula} {v b : δ → ℕ} (X : Typed enc x) (V : Typed enc v) (B : Typed enc b) :
    Typed enc (fun s => variableMenu (x s) (v s) (b s)) := by
  let z := source ((Formula × I) × I)
  let xv := CheckCircuit.fst z
  let o := CheckCircuit.snd z
  let vb := CheckCircuit.snd xv
  let l := rawCode (CheckCircuit.fst xv) o
  let r := CheckCircuit.snd l
  have test := both (eql (CheckCircuit.fst l) (num z 1)) (both (eql (CheckCircuit.fst r) (CheckCircuit.fst vb)) (eql (CheckCircuit.snd r) (CheckCircuit.snd vb)))
  let pred (x : Formula × I) (o : I) := decide (raw x.1 o=(1,x.2.1,x.2.2))
  have ok : Flag (Code.code : (Formula × I) × I → List Sym) (fun s => pred s.1 s.2) := by
    convert test using 2 with t
    simp [pred,Prod.ext_iff,bit]
  let selected := filterWith pred ok (pair X (pair V B)) (yCode X)
  let ix := source I
  exact join (mapList token (idName 5 (CheckCircuit.fst ix) (CheckCircuit.snd ix)) selected) (UnaryRange.singleton (tag 6 V))
private theorem pMenus {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => menusP (x s)) := by
  let z := source I
  let v := CheckCircuit.fst z
  let j := CheckCircuit.snd z
  let g := idName 3 v j
  let bothRows := two (two (idName 2 v (num v 0)) g) (two (idName 2 v (num v 1)) g)
  let group (i j : ℕ) := [[blocker i 0,gate i j],[blocker i 1,gate i j]]
  let outer := flat group bothRows (CheckCircuit.snd z) (rng (CheckCircuit.fst z))
  let all := flat (fun (n i : ℕ) => (List.range n).flatMap (group i)) outer (copyCode X) (rng (CheckCircuit.fst X))
  exact join all (mapList (fun (a : ℕ) => [a]) (UnaryRange.singleton (source ℕ)) (fillPC X))
private theorem qMenus {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => menusQ (x s)) := by
  let ix := source (Formula × I)
  let oc := mapWith occurrenceMenu (occMenu (CheckCircuit.fst ix) (CheckCircuit.snd ix)) X (occCode X)
  let z := source (Formula × ℕ)
  let u := CheckCircuit.snd z
  let f := CheckCircuit.fst z
  let vv := flat (fun (x : Formula) i => [variableMenu x i 0,variableMenu x i 1])
    (two (varMenu f u (num f 0)) (varMenu f u (num f 1))) X (rng (CheckCircuit.fst (CheckCircuit.snd X)))
  exact join (join oc vv) (mapList (fun (a : ℕ) => [a]) (UnaryRange.singleton (source ℕ)) (fillQC X))
private theorem ballotC {c : δ → Names} {p : δ → ℕ} {u : δ → Names} (C : Typed enc c) (P : Typed enc p) (U : Typed enc u) :
    Typed enc (fun s => ballot (c s) (p s) (u s)) := by
  let z := source ((ℕ × Names) × ℕ)
  let pu := CheckCircuit.fst z
  let a := CheckCircuit.snd z
  let pred (z : ℕ × Names) (a : ℕ) := decide (a≠z.1 ∧ a∉z.2)
  have h : Flag (Code.code : (ℕ × Names) × ℕ → List Sym) (fun z => pred z.1 z.2) := by
    convert both (neg (eql a (CheckCircuit.fst pu))) (neg (YoungControl.Verifier.member a (CheckCircuit.snd pu))) using 2 with s
    simp [pred,bit,decide_not]
  exact join (join (reverse U) (UnaryRange.singleton P)) (filterWith pred h (pair P U) C)
theorem rowsC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => rows (x s)) := by
  let z := source (Names × Names)
  let C := CheckCircuit.fst z
  let menu := CheckCircuit.snd z
  let pRows := mapWith (fun (c l : Names) => ballot c p l) (ballotC C (num C p) menu) (baseC X) (pMenus X)
  let qRows := mapWith (fun (c l : Names) => ballot c q l) (ballotC C (num C q) menu) (baseC X) (qMenus X)
  let matchRow := UnaryRange.singleton (ballotC (baseC X) (num X q) (UnaryRange.singleton (num X p)))
  let r := source (Names × ℕ)
  let refRows := mapWith (fun (c : Names) (d : ℕ) => ballot c q [d])
    (ballotC (CheckCircuit.fst r) (num r q) (UnaryRange.singleton (CheckCircuit.snd r))) (baseC X) (refCode X)
  exact join (join (join pRows qRows) matchRow) refRows
end VHC.DodgsonConstruction.Machines


namespace VHC.LooplessCode
open CookPvsNP
abbrev K := MemberScan.Key Unit
private abbrev i : K := .inl .input
private abbrev out : K := .inr ()
private abbrev flags : K := .inl .output
private def record (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=out then .push (if h flags=some .one then .stop else .one) else .keep
def ok (E : List (ℕ × ℕ)) := E.all (fun e => decide (e.1≠e.2))
theorem ok_iff (E : List (ℕ × ℕ)) : ok E ↔ Loopless E := by simp [ok,Loopless]
theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ E : List (ℕ × ℕ), f (Code.code E)=[if ok E then .one else .stop]) ∧
    ∀ w, (¬∃ E : List (ℕ × ℕ), w=Code.code E) → f w=[] := by
  apply StackGuard.compile_codes i out (by decide)
    (.seq EdgeScan.edgeLoop (.seq MemberScan.findMatch (.act record))) _ 50 1
  intro E
  let zero := fun _ : Unit => ([] : List Sym)
  obtain ⟨k,hk,scan⟩ := EdgeScan.edgeTests zero E [] [] []
  simp only [List.append_nil] at scan
  have eq : MemberScan.state zero (Code.code E) [] [] [] = fun j => if j=i then Code.code E else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [eq] at scan
  let bits := (E.map EdgeScan.edgeBit).reverse
  obtain ⟨t,n,hn,find,ht⟩ := MemberScan.find_exec zero [.nil] [] bits
  let dst := MemberScan.state zero [.nil] [] [] t
  have last := StackProg.Exec.act record dst
  have detect (r : List Sym) (h : ∀ x∈r, x=Sym.one ∨ x=.stop) :
      (r.dropWhile (· == Sym.stop)).head?=some Sym.one ↔ Sym.one∈r := by
    induction r with
    | nil => simp
    | cons a r ih =>
      have rest := ih (fun _ hr => h _ (List.mem_cons_of_mem _ hr))
      rcases h a (by simp) with rfl|rfl <;> simp [rest]
  have no : t.head?≠some .one ↔ ok E := by
    rw [ok_iff,EdgeScan.loopless_iff,ht]
    apply not_congr
    apply detect
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    by_cases h : e.1=e.2 <;> simp [EdgeScan.edgeBit,h]
  refine ⟨_,_,StackProg.Exec.seq scan (.seq find last),?_,?_⟩
  · change [if t.head?=some .one then Sym.stop else .one]=[if ok E then .one else .stop]
    by_cases h : t.head?=some .one
    · rw [if_pos h,if_neg (fun e => no.mpr e h)]
    · rw [if_neg h,if_pos (no.mp h)]
  · have sz (es : List (ℕ × ℕ)) : es.length+EdgeScan.valSum es≤(Code.code es).length := by
      induction es with
      | nil => simp [EdgeScan.valSum]
      | cons e es ih =>
        obtain ⟨a,b⟩ := e
        have eq : Code.code ((a,b)::es)=Sym.cons::(Code.code a++(Code.code b++Code.code es)) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.length_cons,List.length_append]
        have ev : EdgeScan.valSum ((a,b)::es)=a+b+EdgeScan.valSum es := rfl
        rw [ev,show (Code.code a).length=a+1 by simp [Code.code],show (Code.code b).length=b+1 by simp [Code.code]] <;> omega
    have := sz E
    simp only [bits,List.length_reverse,List.length_map] at hn
    change k+1+(n+1+1)≤50*((Code.code E).length+1)^1
    simp only [pow_one] <;> omega
end VHC.LooplessCode


namespace VHC.KemenyEncoders
open CookPvsNP CheckCircuit ListPrimitives GraphProduct ListTransforms
abbrev Edge := ℕ × ℕ
abbrev Graph := List ℕ × List ℕ × List Edge × ℕ × ℕ
variable {δ B : Type} [Fintype B] {enc : δ → List B}
private theorem vx {v : δ → ℕ} (h : Typed enc v) : Typed enc (fun s => Kem.vx (v s)) := by
  simpa only [Kem.vx,two_mul] using plus h h
private theorem vp {v : δ → ℕ} (h : Typed enc v) : Typed enc (fun s => Kem.vp (v s)) := by
  simpa only [Kem.vp,two_mul] using plus (plus h h) (show Typed enc (fun _ => (1 : ℕ)) from constOn h _)
private theorem natMem {a : δ → ℕ} {l : δ → List ℕ} (ha : Typed enc a) (hl : Typed enc l) :
    Flag enc (fun s => decide (a s∈l s)) := YoungControl.Verifier.member ha hl
private theorem natDedup {l : δ → List ℕ} (h : Typed enc l) : Typed enc (fun s => (l s).dedup) :=
  dedup h (natMem (CheckCircuit.fst (source (ℕ × List ℕ))) (CheckCircuit.snd (source (ℕ × List ℕ))))
private theorem edgeDedup {l : δ → List Edge} (h : Typed enc l) : Typed enc (fun s => (l s).dedup) := by
  apply dedup h
  have m := GraphProduct.member (CheckCircuit.fst (source (Edge × List Edge))) (CheckCircuit.snd (source (Edge × List Edge)))
  convert m using 2 with x
  congr 1
private theorem duo {α : Type} [Code α] {a b : δ → α} (ha : Typed enc a) (hb : Typed enc b) :
    Typed enc (fun s => [a s,b s]) := join (UnaryRange.singleton ha) (UnaryRange.singleton hb)
private theorem unreg {V U : δ → List ℕ} (v : Typed enc V) (u : Typed enc U) :
    Typed enc (fun s => (U s).filter (fun x => decide (x∉V s))) := by
  let src := source (List ℕ × ℕ)
  have test := neg (natMem (CheckCircuit.snd src) (CheckCircuit.fst src))
  apply filterWith (fun (vs : List ℕ) x => decide (x∉vs)) _ v u
  simpa [decide_not] using test

private theorem doubles {E : δ → List Edge} (e : Typed enc E) : Typed enc
    (fun s => (E s).flatMap (fun z => [(Kem.vp z.1,Kem.vx z.2),(Kem.vp z.2,Kem.vx z.1)])) := by
  let src := CheckCircuit.snd (source (ℕ × Edge))
  let a := CheckCircuit.fst src
  let b := CheckCircuit.snd src
  let row := duo (pair (vp a) (vx b)) (pair (vp b) (vx a))
  exact flat (fun (_ : ℕ) (z : Edge) => [(Kem.vp z.1,Kem.vx z.2),(Kem.vp z.2,Kem.vx z.1)]) row
    (show Typed enc (fun _ => (0 : ℕ)) from constOn e _) e

private theorem selfEdges {l : δ → List ℕ} (ll : Typed enc l) :
    Typed enc (fun s => (l s).map (fun x => (Kem.vx x,Kem.vp x))) :=
  mapList _ (pair (vx (source ℕ)) (vp (source ℕ))) ll

private theorem restrictEdges {v : δ → List ℕ} {E : δ → List Edge} (vs : Typed enc v) (es : Typed enc E) :
    Typed enc (fun s => (E s).filter (fun e => decide (e.1∈v s ∧ e.2∈v s))) := by
  let src := source (List ℕ × Edge)
  let L := CheckCircuit.fst src
  let e := CheckCircuit.snd src
  have check := both (natMem (CheckCircuit.fst e) L) (natMem (CheckCircuit.snd e) L)
  apply filterWith (fun (vs : List ℕ) (e : Edge) => decide (e.1∈vs ∧ e.2∈vs)) _ vs es
  convert check using 2 with z
  rcases z with ⟨vs,a,b⟩
  by_cases h : a∈vs <;> by_cases g : b∈vs <;> simp [bit,h,g]

private theorem validFlag {E : δ → List Edge} {p : δ → ℕ} {V : δ → List ℕ} (e : Typed enc E) (pp : Typed enc p) (v : Typed enc V) :
    Flag enc (fun s => decide (Loopless (E s) ∧ p s∈V s)) := by
  obtain ⟨f,hf,fy,_⟩ := LooplessCode.polytime
  have lp := applyCode (out := fun l => bit (LooplessCode.ok l)) e ⟨f,hf,fy⟩
  have gate := both lp (natMem pp v)
  convert gate using 2 with s
  have same : LooplessCode.ok (E s)=decide (Loopless (E s)) := Bool.eq_iff_iff.mpr (by simp [LooplessCode.ok_iff])
  by_cases h : Loopless (E s) <;> by_cases g : p s∈V s <;> simp [bit,same,h,g]

private theorem guard {α β : Type} [Code α] [Code β] [CodeScan.HasReader α] (F : α → β) (h : Arrow α β F) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ (∀ x, f (Code.code x)=Code.code (F x)) ∧
      ∀ s : List Sym, (∀ x : α,s≠Code.code x) → f s=[] := by
  classical
  obtain ⟨f,hf,fx⟩ := h
  have src : Word (id : List Sym → List Sym) id := ⟨id,id_poly,fun _ => rfl⟩
  obtain ⟨g,hg,spec⟩ := UnaryPair.chooseWord (valid (α := α) src) (CheckCircuit.map src f hf) (constOn src [])
  refine ⟨g,hg,fun x => ?_,fun w hw => ?_⟩
  · have yes : ∃ y : α, Code.code x=Code.code y := ⟨x,rfl⟩
    simpa [yes,fx] using spec (Code.code x)
  · have no : ¬∃ x : α,w=Code.code x := by simpa using hw
    simpa [no] using spec w

theorem prime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : Graph, f (Code.code x)=Code.code (KemP.kpInst x)) ∧
    ∀ s, (∀ x : Graph,s≠Code.code x) → f s=[] := by
  apply guard KemP.kpInst
  let src := source Graph
  let vv := CheckCircuit.fst src
  let uee := CheckCircuit.snd src
  let uu := CheckCircuit.fst uee
  let ekl := CheckCircuit.snd uee
  let ee := CheckCircuit.fst ekl
  let kl := CheckCircuit.snd ekl
  let k := CheckCircuit.fst kl
  let pp := CheckCircuit.snd kl
  let vu := join vv uu
  let cand := natDedup (join (mapList Kem.vx (vx (source ℕ)) vu) (mapList Kem.vp (vp (source ℕ)) vu))
  let fixed := edgeDedup (join (selfEdges vv) (restrictEdges cand (doubles ee)))
  let pool := edgeDedup (selfEdges (unreg vv uu))
  have votes : Arrow Edge (List ℕ) KemP.vote := duo (CheckCircuit.fst (source Edge)) (CheckCircuit.snd (source Edge))
  let data := pair cand (pair (mapList _ votes fixed) (pair (mapList _ votes pool) (pair k (vp pp))))
  let no : List ℕ × List (List ℕ) × List (List ℕ) × ℕ × ℕ := ([],[],[],0,0)
  have h := UnaryPair.chooseWord (validFlag ee pp vv) data (constOn src (Code.code no))
  convert h using 2 with x
  rcases x with ⟨V,U,E,k,p⟩
  by_cases ok : Loopless E ∧ p∈V <;> simp only [KemP.kpInst,id_eq,decide_eq_true_eq,ok,if_true,if_false] <;> rfl

theorem pairVotes {v : δ → List ℕ} {e : δ → Edge} (vs : Typed enc v) (es : Typed enc e) :
    Typed enc (fun s => Kem.pairVotes (v s) (e s)) := by
  let src := source (Edge × ℕ)
  let xy := CheckCircuit.fst src
  let t := CheckCircuit.snd src
  have check := both (neg (GraphProduct.eql t (CheckCircuit.fst xy))) (neg (GraphProduct.eql t (CheckCircuit.snd xy)))
  have cond : Flag (Code.code : Edge × ℕ → List Sym) (fun z => decide (z.2≠z.1.1 ∧ z.2≠z.1.2)) := by
    convert check using 2 with z
    rcases z with ⟨⟨a,b⟩,t⟩
    by_cases h : t=a <;> by_cases g : t=b <;> simp [bit,h,g]
  let rest := filterWith (fun (e : Edge) t => decide (t≠e.1 ∧ t≠e.2)) cond es vs
  let names := duo (CheckCircuit.fst es) (CheckCircuit.snd es)
  exact duo (join names rest) (join (reverse rest) names)

theorem ordinary : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : Graph, f (Code.code x)=Code.code (Kem.kemInst x)) ∧
    ∀ s, (∀ x : Graph,s≠Code.code x) → f s=[] := by
  apply guard Kem.kemInst
  let src := source Graph
  let vv := CheckCircuit.fst src
  let uee := CheckCircuit.snd src
  let uu := CheckCircuit.fst uee
  let ekl := CheckCircuit.snd uee
  let ee := CheckCircuit.fst ekl
  let kl := CheckCircuit.snd ekl
  let k := CheckCircuit.fst kl
  let pp := CheckCircuit.snd kl
  let vu := join vv uu
  let c := join (mapList _ (vx (source ℕ)) vv) (mapList _ (vp (source ℕ)) vu)
  let d := mapList _ (vx (source ℕ)) (unreg vv uu)
  let all := natDedup (join c d)
  let arcs := edgeDedup (restrictEdges all (join (selfEdges vu) (doubles ee)))
  let pairSrc := source (List ℕ × Edge)
  let ballots := flat Kem.pairVotes (pairVotes (CheckCircuit.fst pairSrc) (CheckCircuit.snd pairSrc)) all arcs
  let data := pair c (pair d (pair ballots (pair k (vp pp))))
  let no : List ℕ × List ℕ × List (List ℕ) × ℕ × ℕ := ([],[],[],0,0)
  have h := UnaryPair.chooseWord (validFlag ee pp vv) data (constOn src (Code.code no))
  convert h using 2 with x
  rcases x with ⟨V,U,E,k,p⟩
  by_cases ok : Loopless E ∧ p∈V <;> simp only [Kem.kemInst,id_eq,decide_eq_true_eq,ok,if_true,if_false] <;> rfl
end VHC.KemenyEncoders


namespace VHC.WordSubstitution
open CookPvsNP
variable {A : Type} [Fintype A] [DecidableEq A]
private inductive K where | input | scan | out deriving DecidableEq
private instance : Fintype K where
  elems := {.input,.scan,.out}
  complete := by intro j; cases j <;> simp
private abbrev input := K.input
private abbrev scan := K.scan
private abbrev out := K.out
private def store (xs acc : List A) (j : K) := if j=scan then xs else if j=out then acc else []
private def write (f : A → List A) (n : ℕ) (h : K → Option A) (j : K) : StackAct A :=
  if j=out then match h scan >>= (fun a => (f a)[n]?) with | some b => .push b | none => .keep else .keep
private def chunk (f : A → List A) : ℕ → ℕ → StackProg K A
  | _,0 => .act (fun _ _ => .keep)
  | i,k+1 => .seq (chunk f (i+1) k) (.act (write f i))
private theorem write_eq (w : List A) (i k : ℕ) (acc : List A) :
    (match w[i]? with | some b => StackAct.push b | none => .keep).apply
      (((w.drop (i+1)).take k)++acc) = ((w.drop i).take (k+1))++acc := by
  induction i generalizing w with
  | zero => cases w with | nil => simp [StackAct.apply] | cons a w => rfl
  | succ i ih => cases w with | nil => simp [StackAct.apply] | cons _ t => exact ih t
private theorem chunk_run (f : A → List A) (a : A) (xs acc : List A) (i k : ℕ) :
    (chunk f i k).Exec (store (a::xs) acc)
      (store (a::xs) (((f a).drop i |>.take k)++acc)) (2*k+1) := by
  induction k generalizing i with
  | zero =>
    simp only [chunk,List.take_zero,List.nil_append,Nat.mul_zero,Nat.zero_add]
    exact .act (fun _ _ => .keep) _
  | succ k ih =>
    let r := ((f a).drop (i+1) |>.take k)++acc
    have piece : (StackProg.act (write f i)).Exec (store (a::xs) r)
        (store (a::xs) (((f a).drop i |>.take (k+1))++acc)) 1 := by
      have eq : StackProg.applyAct (write f i) (store (a::xs) r)=
          store (a::xs) (((f a).drop i |>.take (k+1))++acc) := by
        funext j
        cases j with
        | input => rfl
        | scan => rfl
        | out => exact write_eq (f a) i k acc
      rw [←eq]; exact .act _ _
    simpa only [chunk,Nat.mul_succ,Nat.add_assoc] using StackProg.Exec.seq (ih (i+1)) piece
private def sweep (f : A → List A) (k : ℕ) : StackProg K A :=
  .loop (fun h => (h scan).isSome) (.seq (chunk f 0 k) (popProg scan))
private theorem sweep_run (f : A → List A) (k : ℕ) (bound : ∀ a, (f a).length ≤ k) (xs acc : List A) :
    (sweep f k).Exec (store xs acc) (store [] (xs.reverse.flatMap f++acc)) ((2*k+5)*xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact .loopFalse (by rfl)
  | cons a t ih =>
    have ch := chunk_run f a t acc 0 k
    simp only [List.drop_zero,List.take_of_length_le (bound a)] at ch
    have pop := (stack_basic_macros scan (store (a::t) (f a++acc))).2.1
    have eq : Function.update (store (a::t) (f a++acc)) scan
        ((store (a::t) (f a++acc) scan).tail) = store t (f a++acc) := by
      funext j; cases j <;> rfl
    rw [eq] at pop
    have exec := StackProg.Exec.loopTrue (test := fun h : K → Option A => (h scan).isSome)
      (by rfl) (StackProg.Exec.seq ch pop) (ih (f a++acc))
    have cost : 1 + (2*k+1+1+1) + 1 + ((2*k+5)*t.length+1) = (2*k+5)*(a::t).length+1 := by
      rw [List.length_cons,Nat.mul_succ] <;> omega
    rw [cost] at exec
    simpa [sweep,List.reverse_cons,List.append_assoc] using exec

theorem polytime (f : A → List A) (k : ℕ) (bound : ∀ a, (f a).length ≤ k) :
    PolyTimeComputable (fun xs => xs.flatMap f) := by
  let p := (transferProg input (fun j => decide (j=scan))).seq (sweep f k)
  obtain ⟨e,he⟩ := polynomial_absorb (2*k+8) 1 4
  apply stack_program_polytime p input out _ e
  intro w
  let start := fun j : K => if j=input then w else []
  have flip := stack_transfer input (fun j : K => decide (j=scan)) start
  have eq : transferStore input (fun j : K => decide (j=scan)) start = store w.reverse [] := by
    funext j; cases j <;> simp [transferStore,start,store,input,scan,out]
  rw [eq] at flip
  have finish := sweep_run f k bound w.reverse []
  refine ⟨_,_,le_trans ?_ (he w.length),StackProg.Exec.seq flip finish,?_⟩
  · change 3*w.length+1+1+((2*k+5)*w.reverse.length+1) ≤ _
    simp only [List.length_reverse,pow_one,Nat.mul_add,Nat.add_mul,Nat.mul_one] <;> omega
  · simp [store,out,scan]

theorem embeddings {I O U : Type} {fn : List I → List O} {g : List U → List U}
    (i : I ↪ U) (o : O ↪ U) (h : PolyTimeComputable g)
    (agree : ∀ x, g (x.map i) = (fn x).map o) : PolyTimeComputable fn := by
  obtain ⟨Γ,fin,ii,oo,M,k,run⟩ := h
  refine ⟨Γ,fin,⟨fun a => ii (i a),ii.injective.comp i.injective⟩,
    ⟨fun a => oo (o a),oo.injective.comp o.injective⟩,M,k,fun x => ?_⟩
  have r := run (x.map i)
  rw [agree] at r
  simpa only [List.length_map,List.map_map,Function.comp_def,Function.Embedding.coeFn_mk] using r
end VHC.WordSubstitution


namespace VHC.FiniteOutput
open CookPvsNP
structure Machine (I O Q : Type) where
  start : Q
  step : Q → I → Q
  emit : Q → I → List O
def run {I O Q : Type} (M : Machine I O Q) (q : Q) : List I → List O
  | [] => []
  | a::w => M.emit q a ++ run M (M.step q a) w

theorem polytime {I O Q : Type} [Fintype I] [Fintype O] [Fintype Q]
    [DecidableEq I] [DecidableEq O] [DecidableEq Q] (tag : I) (M : Machine I O Q)
    (k : ℕ) (bound : ∀ q a, (M.emit q a).length ≤ k) : PolyTimeComputable (run M M.start) := by
  let U := I ⊕ ((Q × I) ⊕ O)
  let inp : I ↪ U := ⟨Sum.inl, Sum.inl_injective⟩
  let out : O ↪ U := ⟨fun o => Sum.inr (Sum.inr o), Sum.inr_injective.comp Sum.inr_injective⟩
  let T : CookSequential.Transducer U Q := {
    start := M.start
    step := fun q s => match s with | .inl a => M.step q a | .inr _ => q
    emit := fun q s => match s with | .inl a => some (.inr (.inl (q,a))) | .inr _ => none }
  let subst : U → List U := fun s => match s with
    | .inr (.inl (q,a)) => (M.emit q a).map out
    | _ => []
  have size (s : U) : (subst s).length ≤ k := by
    rcases s with a|z
    · exact Nat.zero_le _
    · rcases z with ⟨q,a⟩|o
      · simpa [subst] using bound q a
      · exact Nat.zero_le _
  have h := polyTimeComputable_comp (CookSequential.output T T.start) (fun w => w.flatMap subst)
    (CookSequential.polytime T (inp tag)) (WordSubstitution.polytime subst k size)
  apply WordSubstitution.embeddings inp out h
  intro w
  change (CookSequential.output T M.start (w.map inp)).flatMap subst = (run M M.start w).map out
  generalize M.start=q
  induction w generalizing q with
  | nil => rfl
  | cons a t ih =>
    simpa [CookSequential.output,T,inp,subst,run] using congrArg (fun w => (M.emit q a).map out ++ w) (ih (M.step q a))
end VHC.FiniteOutput


namespace VHC.VCMAWord.Parser
open BudgetCoreExchange FiniteOutput CheckCircuit
inductive Q where | first | second | fresh | sign (b : Bool) | digits (b : Bool) deriving DecidableEq
instance : Fintype Q where
  elems := {.first,.second,.fresh,.sign true,.sign false,.digits true,.digits false}
  complete := by intro s; cases s <;> simp_all <;> rename_i b <;> cases b <;> simp
def prefixOf : Q → List Sym
  | .fresh => [.cons]
  | .digits b => .stop :: Code.code b.toNat
  | _ => []
private def step (q : Q) : QSym → Q
  | .one => q
  | .sep => if q = .first then .second else .fresh
  | .pos => .sign true
  | .neg => .sign false
  | .xv | .yv => match q with | .sign b => .digits b | _ => .digits false
  | .endTerm => .fresh
private def emit (q : Q) : QSym → List Sym
  | .one => [.one]
  | .sep | .xv => [.stop]
  | .yv => [.one,.stop]
  | .pos | .neg => prefixOf q ++ [.cons]
  | .endTerm => prefixOf q ++ [.nil]
def machine : Machine QSym Sym Q := ⟨.first,step,emit⟩

private theorem next (q : Q) (a : QSym) (w : List QSym) :
    run machine q (a::w)=emit q a ++ run machine (step q a) w := rfl
private theorem ones (q : Q) (n : ℕ) (r : List QSym) :
    run machine q (List.replicate n .one ++ r) = List.replicate n .one ++ run machine q r := by
  induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,run,machine,emit,step] using congrArg (List.cons Sym.one) ih
private theorem term (q : Q) {n m : ℕ} (t : List (Lit n m)) (tail : List QSym) :
    run machine q (t.flatMap DNF.encodeLit ++ .endTerm :: tail) =
      prefixOf q ++ (Code.code (t.map literal) ++ run machine .fresh tail) := by
  induction t generalizing q with
  | nil => simp [run,machine,emit,step,Code.code]
  | cons l t ih =>
    rcases l with ⟨v,b⟩
    cases v with
    | inl i =>
      cases b <;> simp only [List.flatMap_cons,List.map_cons,DNF.encodeLit,Bool.false_eq_true,if_false,if_true,
        List.cons_append,List.append_assoc,next,step,emit,List.singleton_append]
      all_goals rw [ones,ih]; simp [literal,prefixOf,Code.code,List.append_assoc]
    | inr i =>
      cases b <;> simp only [List.flatMap_cons,List.map_cons,DNF.encodeLit,Bool.false_eq_true,if_false,if_true,
        List.cons_append,List.append_assoc,next,step,emit,List.singleton_append]
      all_goals rw [ones,ih]; simp [literal,prefixOf,Code.code,List.append_assoc]
private theorem terms {n m : ℕ} (ts : List (List (Lit n m))) :
    run machine .fresh (ts.flatMap (fun t => t.flatMap DNF.encodeLit ++ [.endTerm])) ++ [.nil] =
      Code.code (ts.map (List.map literal)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.singleton_append,term,List.map_cons,prefixOf]
    simpa [Code.code,List.append_assoc] using congrArg (fun w => Sym.cons :: (Code.code (t.map literal) ++ w)) ih

def parse (w : List QSym) := run machine .first w ++ [.nil]
theorem parses (φ : DNF) : parse φ.encode=Code.code (forget φ) := by
  simp only [parse,DNF.encode,List.append_assoc,List.cons_append,ones,next,emit,step,ite_true,if_false,reduceCtorEq,List.singleton_append]
  change _ = Code.code φ.n ++ (Code.code φ.m ++ Code.code (φ.terms.map (List.map literal)))
  simpa [Code.code,List.append_assoc] using congrArg (fun w => Code.code φ.n ++ (Code.code φ.m ++ w)) (terms φ.terms)
theorem computable : CookPvsNP.PolyTimeComputable parse := by
  have bound (q : Q) (a : QSym) : (emit q a).length ≤ 6 := by
    cases q <;> cases a <;> first | decide | rename_i b; cases b <;> decide
  have h : Word id (run machine machine.start) := ⟨_,FiniteOutput.polytime .one machine 6 bound,fun _ => rfl⟩
  obtain ⟨f,hf,agree⟩ := CheckCircuit.append h (ListPrimitives.constOn h [Sym.nil])
  have eq : f = parse := funext agree
  simpa only [eq] using hf
end VHC.VCMAWord.Parser


namespace VHC.VCMAWord
open BudgetCoreExchange CheckCircuit ListPrimitives CookPvsNP

private def spellingMachine : FiniteOutput.Machine QSym Sym Unit := {
  start := ()
  step := fun _ _ => ()
  emit := fun _ a => .cons :: Code.code (label a) }
private theorem original : Typed id (fun w : List QSym => w.map label) := by
  have lim (q : Unit) (a : QSym) : (spellingMachine.emit q a).length ≤ 8 := by cases q; cases a <;> decide
  have h : Word id (FiniteOutput.run spellingMachine ()) :=
    ⟨_,FiniteOutput.polytime .one spellingMachine 8 lim,fun _ => rfl⟩
  have hs (w : List QSym) : FiniteOutput.run spellingMachine () w ++ [Sym.nil]=Code.code (w.map label) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      simpa [FiniteOutput.run,spellingMachine,Code.code,List.append_assoc] using
        congrArg (fun u => Sym.cons :: (Code.code (label a) ++ u)) ih
  simpa only [hs] using CheckCircuit.append h (constOn h [Sym.nil])

private def formulaParser : Parse.Parser Formula :=
  let n := Parse.natParser
  Parse.prodParser n (Parse.prodParser n (Parse.listParser (Parse.listParser (Parse.prodParser n (Parse.prodParser n n)))))
private def decoded (s : List QSym) : Formula := (Parse.decode formulaParser (Parser.parse s)).getD (0,0,[])
private theorem decodeGood (φ : DNF) : decoded φ.encode=forget φ := by
  unfold decoded
  rw [(Parse.decode_spec formulaParser _ _).2 (Parser.parses φ)]; rfl
private theorem decodeMachine : Typed id decoded := by
  classical
  have raw : Word id Parser.parse := ⟨_,Parser.computable,fun _ => rfl⟩
  have h := UnaryPair.chooseWord (valid (α := Formula) raw) raw (constOn raw (Code.code ((0,0,[]) : Formula)))
  convert h using 2 with w
  cases e : Parse.decode formulaParser (Parser.parse w) with
  | none =>
    have bad : ¬ ∃ x : Formula, Parser.parse w=Code.code x := by
      rintro ⟨x,hx⟩; have := (Parse.decode_spec formulaParser _ _).2 hx; simp [e] at this
    simp [decoded,e,bad]
  | some x =>
    have pos := (Parse.decode_spec formulaParser _ _).1 e
    have good : ∃ y : Formula, Parser.parse w=Code.code y := ⟨x,pos⟩
    unfold decoded
    rw [e,if_pos (decide_eq_true good)]
    exact pos.symm

theorem guardedFormulaMap {H : Type} [Code H] (g : Formula → H) (code : GraphProduct.Arrow Formula H g) :
    ∃ f : List QSym → List Sym, PolyTimeComputable f ∧
      (∀ φ : DNF, f φ.encode = Code.code (g (forget φ))) ∧
      ∀ s : List QSym, (∀ φ : DNF, s ≠ φ.encode) → f s=[] := by
  have spelling := applyCode (out := fun x => Code.code (render x)) decodeMachine Checks.renderMachine
  have well := applyCode (out := fun x => bit (formulaOK x)) decodeMachine Checks.validMachine
  have graphM := applyCode (out := fun x => Code.code (g x)) decodeMachine code
  have ok := both well (Checks.same spelling original)
  obtain ⟨f,hf,spec⟩ := UnaryPair.chooseWord ok graphM (constOn graphM [])
  refine ⟨f,hf,?_,?_⟩
  · intro φ; rw [show φ.encode = id φ.encode by rfl,spec]
    simp [decodeGood,valid_forget,render_forget]
  · intro w invalid
    rw [show w = id w by rfl,spec]
    by_cases h : formulaOK (decoded w) && decide (render (decoded w)=w.map label)
    · obtain ⟨hvalid,hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨φ,eq⟩ := valid_lifts _ hvalid
      have sameWords : φ.encode.map label = w.map label := by
        rw [←render_forget,eq]; exact of_decide_eq_true hs
      exact (invalid φ ((List.map_injective_iff.mpr label_injective) sameWords).symm).elim
    · simp [h]
theorem reductionMachine :
    ∃ f : List QSym → List Sym, PolyTimeComputable f ∧
      (∀ φ : DNF, f φ.encode = Code.code (VCMA.inst φ)) ∧
      ∀ s : List QSym, (∀ φ : DNF, s ≠ φ.encode) → f s=[] := by
  simpa only [agrees] using guardedFormulaMap graph graphMachine
end VHC.VCMAWord


namespace VHC.DodgsonConstruction.Machines
open CookPvsNP VCMAWord CheckCircuit GraphProduct ListTransforms ListPrimitives
variable {B δ : Type} [Fintype B] {enc : δ → List B}
private theorem repeatEdge {n : δ → ℕ} {e : δ → I} (N : Typed enc n) (E : Typed enc e) :
    Typed enc (fun s => List.replicate (n s) (e s)) := by
  let z := source (I × ℕ)
  have h := mapWith (fun (a : I) (_ : ℕ) => a) (CheckCircuit.fst z) E (rng N)
  simpa only [List.map_const',List.length_range] using h
private theorem withoutNames {a b : δ → Names} (A : Typed enc a) (B : Typed enc b) :
    Typed enc (fun s => (a s).filter (fun x => x∉b s)) := by
  let z := source (Names × ℕ)
  have absent : Flag (Code.code : Names × ℕ → List Sym) (fun z => decide (z.2∉z.1)) := by
    simpa only [decide_not,id_eq] using neg (YoungControl.Verifier.member (CheckCircuit.snd z) (CheckCircuit.fst z))
  exact filterWith (fun (l : Names) (i : ℕ) => decide (i∉l)) absent B A
theorem edgeC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => edges (x s)) := by
  let o := ordinaryC X
  let d := refCode X
  let b := boundC X
  let pEdges := mapWith (fun (i j : ℕ) => (i,j)) (source I) (num X p) (withoutNames o (targPC X))
  let qEdges := mapWith (fun (i j : ℕ) => (i,j)) (source I) (num X q) (withoutNames o (targQC X))
  let ranks := rng b
  have tr := (split ranks 0).2
  have tr' := (split tr 0).2
  have adj : Typed enc (fun s => bound (x s)-2) := by
    simpa only [List.length_tail,List.length_range,Nat.sub_sub] using IndexedLists.length tr'
  let z := source I
  let pRef := flat (fun n r => List.replicate n (p,r)) (repeatEdge (CheckCircuit.fst z) (pair (num z p) (CheckCircuit.snd z))) adj d
  let inner := source (I × ℕ)
  let bv := CheckCircuit.fst inner
  let mult := repeatEdge (CheckCircuit.fst bv) (pair (CheckCircuit.snd bv) (CheckCircuit.snd inner))
  let outer := source ((ℕ × Names) × ℕ)
  let nb := CheckCircuit.fst outer
  let each := flat (fun (nr : I) a => List.replicate nr.1 (nr.2,a)) mult
    (pair (CheckCircuit.fst nb) (CheckCircuit.snd outer)) (CheckCircuit.snd nb)
  let vs := flat (fun (z : ℕ × Names) r => z.2.flatMap (fun a => List.replicate z.1 (r,a))) each (pair b o) d
  let dz := source (ℕ × I)
  let e := CheckCircuit.snd dz
  have inc : Flag (Code.code : ℕ × I → List Sym) (fun s => decide (s.2.1 < s.2.2)) := by
    simpa only [←decide_not,Nat.not_le,id_eq] using neg (le (CheckCircuit.snd e) (CheckCircuit.fst e))
  have last := filterWith (fun (_ : ℕ) (e : I) => decide (e.1 < e.2)) inc (num X 0) (GraphProduct.product d d)
  exact join (join (join (join pEdges qEdges) pRef) vs) last
theorem votesC {x : δ → Formula} (X : Typed enc x) : Typed enc (fun s => votes (x s)) := by
  let row := source Names
  let neut := concat (fun (v : Names) => [v,v.reverse]) (two row (reverse row)) (rowsC X)
  let z := source (Names × I)
  have mc := flat Kem.pairVotes (KemenyEncoders.pairVotes (CheckCircuit.fst z) (CheckCircuit.snd z)) (baseC X) (edgeC X)
  exact join neut mc
theorem addCode : Arrow Formula _ addition := by
  let X := source Formula
  let N := CheckCircuit.fst X
  have dbl : Typed (Code.code : Formula → List Sym) (fun x => 2*x.1) := by simpa only [two_mul,id_eq] using plus N N
  exact pair (withoutNames (baseC X) (blockCode X)) (pair (blockCode X) (pair (votesC X) (pair dbl (num X p))))
theorem delCode : Arrow Formula _ deletion := by
  let X := source Formula
  exact pair (baseC X) (pair (votesC X) (pair (CheckCircuit.fst X) (num X p)))
end VHC.DodgsonConstruction.Machines


namespace VHC.DodgsonConstruction
open BudgetCoreExchange CookPvsNP VCMAWord
private theorem encoded {α : Type} [Code α] (test : α → Prop) (parser : Parse.Parser α) (g : Formula → α)
    (machine : GraphProduct.Arrow Formula α g) (nonempty : ∀ x : α,Code.code x≠[]) (sem : ∀ φ : DNF,φ.QTrue ↔ test (g (forget φ))) :
    PolyReducible QSAT2 (langOf test) := by
  obtain ⟨f,hf,yes,no⟩ := guardedFormulaMap g machine
  refine ⟨f,hf,fun s => ?_⟩
  constructor
  · rintro ⟨φ,h,rfl⟩; exact ⟨_,(sem φ).1 h,yes φ⟩
  · rintro ⟨x,h,eq⟩
    by_cases hs : ∃ φ : DNF,s=φ.encode
    · obtain ⟨φ,rfl⟩ := hs
      have e := (yes φ).symm.trans eq
      have val := Option.some.inj (((Parse.decode_spec parser _ _).2 rfl).symm.trans ((Parse.decode_spec parser _ _).2 e))
      exact ⟨φ,(sem φ).2 (val.symm ▸ h),rfl⟩
    · rw [no _ (fun φ e => hs ⟨φ,e⟩)] at eq
      exact (nonempty x eq.symm).elim
theorem ccac_hard (sem : ∀ φ : DNF,φ.QTrue ↔ CCAC DodgsonWinner (DodControl.addInstance φ)) :
    QSAT2Hard (langOf (CCAC DodgsonWinner)) := by
  let n := Parse.natParser
  let l := Parse.listParser n
  let parser := Parse.prodParser l (Parse.prodParser l (Parse.prodParser (Parse.listParser l) (Parse.prodParser n n)))
  apply encoded _ parser addition Machines.addCode _ sem
  rintro ⟨C,D,V,k,p⟩; simp [Code.code]
theorem ccdc_hard (sem : ∀ φ : DNF,φ.QTrue ↔ CCDC DodgsonWinner (DodControl.deleteInstance φ)) :
    QSAT2Hard (langOf (CCDC DodgsonWinner)) := by
  let n := Parse.natParser
  let l := Parse.listParser n
  let parser := Parse.prodParser l (Parse.prodParser (Parse.listParser l) (Parse.prodParser n n))
  apply encoded _ parser deletion Machines.delCode _ sem
  rintro ⟨C,V,k,p⟩; simp [Code.code]
end VHC.DodgsonConstruction


open VHC
theorem solution : Sigma2PQ (CCAC DodgsonWinner) :=
  ⟨dodgson_ccac_sigma2,DodgsonConstruction.ccac_hard dodgson_ccac_construction_correct⟩
