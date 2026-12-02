-- Prove2me | solution 1 for IPSToQuadraticTwoOccurrenceFactorCore.k2_p06_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T15:11:58.960633+00:00
-- url     : https://prove2.me/submissions/27c8ed1a-02df-4388-95e0-6c0407761ad3

import Definitions.hex_3b.hex_f8.Def_Def_IPSToQuadraticTwoOccurrenceFactorCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FinCases

-- base circuit definitions
namespace BooleanCorrectionIPSUniform

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- A topologically ordered arithmetic DAG. An input index names a formal input;
all gate references point strictly backward, so the list is an actual shared DAG. -/
inductive Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure DAG (ι : Type*) where
  gates : List (Gate ι)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

 def gateValue {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : Gate ι → R
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def dagValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate =>
    values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : DAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagOutputsPoly {ι : Type*} (c : DAG ι) : List (Poly ι) :=
  c.outputs.map (dagPoly c)

/-- Declared explicit unary-label encoding: one unit per gate and per output,
plus the unary lengths of every variable and gate label. In particular, labels
are charged rather than being free names. -/
def dagEncodingBits {ι : Type*} [Fintype ι] (c : DAG ι)
    (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    (c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0) +
    c.outputs.foldl (fun z o => z + o + 1) 0

/-- Explicit CNF literals: `positive = true` denotes x, false denotes ¬x.
A clause is a finite set, so repeated literals have already been removed. -/
abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))

def literalFalsity {n : Nat} (l : Literal n) : Poly (Fin n) :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) : Poly (Fin n) :=
  ∏ l ∈ clause, literalFalsity l

def boolAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clausePolynomial (φ.get ⟨j.val, j.isLt⟩)

def boolPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (boolPoint a) (cnfPolynomial φ j) = 1

/-- Unary explicit encoding of a clause list and all variable labels, including
one polarity bit and delimiters per literal. -/
def cnfEncodingBits {n : Nat} (φ : CNF n) : Nat :=
  n + φ.length + φ.foldl (fun z clause => z + 1 +
    (clause.toList.foldl (fun w l => w + l.1.val + 2) 0)) 0

abbrev IPSVar (n m : Nat) := Sum (Fin n) (Sum (Fin m) (Fin n))
abbrev IPSPoly (n m : Nat) := Poly (IPSVar n m)

def ipsZeroSubstitution {n m : Nat} : IPSVar n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def ipsGeneratorSubstitution {n : Nat} (φ : CNF n) :
    IPSVar n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfPolynomial φ j
  | Sum.inr (Sum.inr i) => boolAxiom i

def circuitIPSCertificate {n : Nat} (φ : CNF n)
    (c : DAG (IPSVar n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length)) (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (ipsGeneratorSubstitution φ) (dagPoly c o) = 1

/-- The polynomial identity for a correction witness, stated separately to avoid
encoding an output polynomial as an opaque certificate object. -/
def CorrectionIdentity {n : Nat} (P : DAG (Fin n)) (o : Nat)
    (Q : DAG (Fin n)) : Prop :=
  dagPoly P o = ∑ i : Fin n,
    boolAxiom i * (dagOutputsPoly Q).getD i.val 0

/-- Exact uniform correction statement with formal identity. -/
def UniformBooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (P : DAG (Fin n)) (o : Nat),
    o ∈ P.outputs → BooleanZero (dagPoly P o) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity P o Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀

/-- A: every explicitly encoded UNSAT CNF has a bounded-size, bounded semantic
degree circuit IPS certificate; all x, clause placeholders y, and Boolean
placeholders z are variables of degree one in the joint certificate polynomial. -/
def UniformCNFIPS : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (φ : CNF n), CNFUnsatisfiable φ →
    ∃ (C : DAG (IPSVar n φ.length)) (o : Nat),
      circuitIPSCertificate φ C o ∧
      (dagPoly C o).totalDegree ≤ (cnfEncodingBits φ + n + 1) ^ k * c₀ ∧
      dagEncodingBits C (fun v => match v with
        | Sum.inl i => i.val + 1
        | Sum.inr (Sum.inl j) => j.val + 1
        | Sum.inr (Sum.inr i) => i.val + 1) ≤
        (cnfEncodingBits φ + n + 1) ^ k * c₀

/-- Candidate theorem only: neither uniform statement is asserted individually. -/
def BooleanCorrectionIPSUniformEquivalence : Prop :=
  UniformCNFIPS ↔ UniformBooleanCorrectionExact

end
end BooleanCorrectionIPSUniform

-- base circuit lemmas
-- Source module: CorrectionTreeCompile
noncomputable section
namespace BooleanCorrectionIPSUniform.Construction
open MvPolynomial

inductive Expr (ι : Type*) where
  | input (i : ι) | one | add (a b : Expr ι) | mul (a b : Expr ι)
namespace Expr
variable {ι : Type*}
def poly : Expr ι → Poly ι | .input i => X i | .one => 1 | .add a b=>a.poly+b.poly | .mul a b=>a.poly*b.poly
def size : Expr ι → ℕ | .input _ | .one => 1 | .add a b | .mul a b => a.size+b.size+1

def ok (k : ℕ) : Gate ι → Prop | .add i j | .mul i j => i<k ∧ j<k | _=>True
private def push (T : DAG ι) (g : Gate ι) (h : ok T.gates.length g) : DAG ι :=
 ⟨T.gates++[g],[],by
    intro k hk; by_cases h' : k<T.gates.length
    · rw [List.getElem?_append_left h']; exact T.referencesEarlier k h'
    · simp only [List.length_append,List.length_singleton] at hk; have he : k=T.gates.length := by omega
      subst k; rw [List.getElem?_concat_length]; cases g <;> exact h,
  by simp⟩

private theorem val_len (T : DAG ι) : (dagValues T (fun i=>X i : ι→Poly ι)).length = T.gates.length := by
  have hh (g : List (Gate ι)) (vs : List (Poly ι)) : (g.foldl (fun s e=>s++[gateValue (fun i=>X i) s e]) vs).length = vs.length+g.length := by
    induction g generalizing vs with
    | nil => simp
    | cons a l ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
  exact (hh _ []).trans (Nat.zero_add _)

def Has (T : DAG ι) (v : Poly ι) := ∃ i,i<T.gates.length ∧ dagPoly T i=v
structure Ext (T U : DAG ι) (k : ℕ) : Prop where
  length : U.gates.length=T.gates.length+k
  stable : ∀i,i<T.gates.length→dagPoly U i=dagPoly T i
theorem Ext.keep {T U : DAG ι} {k : ℕ} {v : Poly ι} (e : Ext T U k) (h : Has T v) : Has U v := by
  obtain ⟨i,hi,hv⟩ := h; exact ⟨i,by rw [e.length]; omega,(e.stable _ hi).trans hv⟩
theorem Ext.trans {T U V : DAG ι} {k l : ℕ} (e : Ext T U k) (f : Ext U V l) : Ext T V (k+l) :=
  ⟨by rw [f.length,e.length,Nat.add_assoc],fun i hi=>(f.stable i (by rw [e.length]; omega)).trans (e.stable i hi)⟩

theorem emit_last (T : DAG ι) (g : Gate ι) (h : ok T.gates.length g) : ∃ U, Ext T U 1 ∧ dagPoly U T.gates.length=gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g := by
  let U := push T g h
  have hlen : U.gates.length=T.gates.length+1 := by simp [U,push]
  have hv : dagValues U (fun i=>X i : ι→Poly ι) = dagValues T (fun i=>X i) ++ [gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g] := by simp [U,push,dagValues,List.foldl_append]
  refine ⟨U,⟨hlen,?_⟩,?_⟩
  · intro i hi; unfold dagPoly dagOutput; rw [hv]; unfold List.getD
    rw [List.getElem?_append_left (by rwa [val_len])]
  · unfold dagPoly dagOutput; rw [hv]; unfold List.getD; rw [←val_len T,List.getElem?_concat_length]; rfl

theorem emit (T : DAG ι) (g : Gate ι) (h : ok T.gates.length g) : ∃ U, Ext T U 1 ∧ Has U (gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g) := by
  obtain ⟨U,e,hw⟩:=emit_last T g h; exact ⟨U,e,T.gates.length,by rw [e.length]; omega,hw⟩

theorem compile_into (x : Expr ι) (T : DAG ι) : ∃ U,Ext T U x.size ∧ Has U x.poly := by
  induction x generalizing T with
  | input i => exact emit T (.input i) trivial
  | one => exact emit T .one trivial
  | add a b ha hb =>
    obtain ⟨U,e,ah⟩ := ha T; obtain ⟨V,f,bh⟩ := hb U; obtain ⟨i,hi,hv⟩ := f.keep ah; obtain ⟨j,hj,hw⟩ := bh
    obtain ⟨W,g,h⟩ := emit V (.add i j) ⟨hi,hj⟩
    change Has W (dagPoly V i + dagPoly V j) at h; rw [hv,hw] at h; exact ⟨W,(e.trans f).trans g,h⟩
  | mul a b ha hb =>
    obtain ⟨U,e,ah⟩ := ha T; obtain ⟨V,f,bh⟩ := hb U; obtain ⟨i,hi,hv⟩ := f.keep ah; obtain ⟨j,hj,hw⟩ := bh
    obtain ⟨W,g,h⟩ := emit V (.mul i j) ⟨hi,hj⟩
    change Has W (dagPoly V i * dagPoly V j) at h; rw [hv,hw] at h; exact ⟨W,(e.trans f).trans g,h⟩

theorem compile (x : Expr ι) : ∃ c : DAG ι, ∃ o∈c.outputs, dagPoly c o=x.poly ∧ c.gates.length=x.size ∧ c.outputs=[o] := by
  let T : DAG ι := ⟨[],[],by simp,by simp⟩
  obtain ⟨U,e,i,hi,hv⟩ := compile_into x T
  let V : DAG ι := {U with outputs:=[i], outputsValid:=by simpa using hi}
  exact ⟨V,i,by simp [V],hv,by simpa [V,T] using e.length,rfl⟩

end Expr
end BooleanCorrectionIPSUniform.Construction

-- Source module: ShareCorrDAG
noncomputable section
open Classical MvPolynomial
namespace BooleanCorrectionIPSUniform
namespace ShareCorrectionDAG

def mapGate {ι κ : Type*} (f : ι → κ) : Gate ι → Gate κ
  | .input i => .input (f i)
  | .zero => .zero
  | .one => .one
  | .add a b => .add a b
  | .mul a b => .mul a b

/-- Relabel only the formal inputs of a DAG. Topological gate references are preserved. -/
def relabel {ι κ : Type*} (f : ι → κ) (Q : DAG ι) : DAG κ :=
  ⟨Q.gates.map (mapGate f), Q.outputs,
    by
      intro pos hpos
      have hlen : (Q.gates.map (mapGate f)).length = Q.gates.length := by simp
      have hp : pos < Q.gates.length := by simpa [hlen] using hpos
      have hget := Q.referencesEarlier pos hp
      rw [List.getElem?_map]
      cases hg : Q.gates[pos]? with
      | none => simp [hg]
      | some g =>
          rw [hg] at hget
          cases g <;> exact hget,
    by simpa using Q.outputsValid⟩

theorem rename_get {ι κ : Type*} (f : ι→κ) (vs : List (Poly ι)) (i : ℕ) :
    (vs.map (fun p=>rename f p)).getD i 0=rename f (vs.getD i 0) := by
  unfold List.getD; rw [List.getElem?_map]; cases vs[i]? <;> simp

theorem gateValue_relabel {ι κ : Type*} (f : ι → κ)
    (vs : List (Poly ι)) (g : Gate ι) :
    gateValue (fun i : κ => (X i : Poly κ)) (vs.map (fun p => rename f p))
      (mapGate (ι := ι) (κ := κ) f g) =
      rename f (gateValue (fun i : ι => X i) vs g) := by
  cases g <;> simp only [mapGate,gateValue,rename_get,rename_X,map_zero,map_one,map_add,map_mul]

theorem relabel_values {ι κ : Type*} (f : ι→κ) (Q : DAG ι) :
    dagValues (relabel f Q) (fun i : κ=>(X i : Poly κ))=(dagValues Q (fun i : ι=>(X i : Poly ι))).map (fun p=>rename f p) := by
  have go (gs : List (Gate ι)) (vs : List (Poly ι)) :
      (gs.map (mapGate f)).foldl (fun s g=>s++[gateValue (fun i : κ=>(X i : Poly κ)) s g]) (vs.map (fun p=>rename f p)) =
      (gs.foldl (fun s g=>s++[gateValue (fun i : ι=>(X i : Poly ι)) s g]) vs).map (fun p=>rename f p) := by
    induction gs generalizing vs with
    | nil => rfl
    | cons g gs ih => simpa only [List.map_cons,List.map_nil,List.foldl_cons,List.map_append,gateValue_relabel] using ih (vs++[gateValue (fun i : ι=>(X i : Poly ι)) vs g])
  exact go Q.gates []

theorem relabel_poly {ι κ : Type*} (f : ι→κ) (Q : DAG ι) (i : ℕ) :
    dagPoly (relabel f Q) i=rename f (dagPoly Q i) := by
  unfold dagPoly dagOutput; rw [relabel_values,rename_get]

end ShareCorrectionDAG
end BooleanCorrectionIPSUniform

-- Source module: CNFCanonicalCorrection
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace BooleanCorrectionIPSUniform

def unsatProduct {n : ℕ} (φ : CNF n) : Poly (Fin n) := ∏j : Fin φ.length,(1+cnfPolynomial φ j)

theorem unsatProduct_zero {n : ℕ} (φ : CNF n) (h : CNFUnsatisfiable φ) : BooleanZero (unsatProduct φ) := by
  intro a; obtain ⟨j,hj⟩:=h a; unfold unsatProduct; rw [map_prod]; apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [map_add,map_one,hj,CharTwo.add_self_eq_zero]

def correctionSource {n m : ℕ} (Q : Fin n→Poly (Fin n)) : IPSPoly n m :=
  1+(∏j : Fin m,(1+X (Sum.inr (Sum.inl j))))+∑i : Fin n,X (Sum.inr (Sum.inr i))*rename (fun x : Fin n=>(Sum.inl x : IPSVar n m)) (Q i)

theorem correct_source {n : ℕ} (φ : CNF n) (Q : Fin n→Poly (Fin n))
    (eq : unsatProduct φ=∑i : Fin n,boolAxiom i*Q i) :
    aeval (ipsZeroSubstitution (n:=n) (m:=φ.length)) (correctionSource Q)=0 ∧
    aeval (ipsGeneratorSubstitution φ) (correctionSource Q)=1 := by
  have preserve (p : Poly (Fin n)) : aeval (ipsGeneratorSubstitution φ) (rename (fun x : Fin n=>(Sum.inl x : IPSVar n φ.length)) p)=p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => simp [hp,ipsGeneratorSubstitution]
  constructor
  · simp [correctionSource,ipsZeroSubstitution,CharTwo.add_self_eq_zero]
  · simp only [correctionSource,map_add,map_one,map_prod,map_sum,map_mul,aeval_X,ipsGeneratorSubstitution,preserve]
    change 1+unsatProduct φ+(∑i,boolAxiom i*Q i)=1
    rw [←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem correction_source_degree {n m d : ℕ} (Q : Fin n→Poly (Fin n)) (deg : ∀i,(Q i).totalDegree≤d) :
    (correctionSource (m:=m) Q).totalDegree≤max m (d+1) := by
  have left : (∏j : Fin m,(1+(X (Sum.inr (Sum.inl j)) : IPSPoly n m))).totalDegree≤m := by
    refine (totalDegree_finsetProd ..).trans ?_
    calc _ ≤ ∑_ : Fin m,1 := by
           apply Finset.sum_le_sum; intro i _; exact (totalDegree_add _ _).trans (by simp)
         _ = _ := by simp
  have right : (∑i : Fin n,(X (Sum.inr (Sum.inr i)) : IPSPoly n m)*rename (fun x : Fin n=>(Sum.inl x : IPSVar n m)) (Q i)).totalDegree≤d+1 := by
    apply totalDegree_finsetSum_le; intro i _
    have h:=totalDegree_rename_le (fun x : Fin n=>(Sum.inl x : IPSVar n m)) (Q i)
    have k:=totalDegree_mul (X (Sum.inr (Sum.inr i)) : IPSPoly n m) (rename (fun x : Fin n=>(Sum.inl x : IPSVar n m)) (Q i)); rw [totalDegree_X] at k; have :=deg i; omega
  unfold correctionSource; exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp) (left.trans (Nat.le_max_left ..)) )) (right.trans (Nat.le_max_right ..)))

end BooleanCorrectionIPSUniform

-- Source module: UniformShareCircuit
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace BooleanCorrectionIPSUniform.Construction
open Expr

theorem add_nodes {ι : Type*} {T : DAG ι} {a b : Poly ι} (ha : Has T a) (hb : Has T b) : ∃U,Ext T U 1 ∧ Has U (a+b) := by
  obtain ⟨i,hi,vi⟩:=ha; obtain ⟨j,hj,vj⟩:=hb; obtain ⟨U,ext,h⟩:=emit T (.add i j) ⟨hi,hj⟩
  change Has U (dagPoly T i+dagPoly T j) at h; exact ⟨U,ext,vi ▸ vj ▸ h⟩

theorem mul_nodes {ι : Type*} {T : DAG ι} {a b : Poly ι} (ha : Has T a) (hb : Has T b) : ∃U,Ext T U 1 ∧ Has U (a*b) := by
  obtain ⟨i,hi,vi⟩:=ha; obtain ⟨j,hj,vj⟩:=hb; obtain ⟨U,ext,h⟩:=emit T (.mul i j) ⟨hi,hj⟩
  change Has U (dagPoly T i*dagPoly T j) at h; exact ⟨U,ext,vi ▸ vj ▸ h⟩

private def yTree {n m : ℕ} : List (Fin m)→Expr (IPSVar n m)
  | []=>.one
  | j::js=>.mul (.add .one (.input (Sum.inr (Sum.inl j)))) (yTree js)

private theorem ySize {n m : ℕ} (js : List (Fin m)) : (yTree (n:=n) js).size=4*js.length+1 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [yTree,Expr.size,ih]; omega

private theorem yValue {n m : ℕ} (js : List (Fin m)) : (yTree (n:=n) js).poly=(js.map (fun j=>(1+X (Sum.inr (Sum.inl j)) : IPSPoly n m))).prod := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [yTree,Expr.poly,ih]

private theorem appendZ {n m : ℕ} (q : Fin n→IPSPoly n m) (T : DAG (IPSVar n m)) (ready : ∀i,Has T (q i))
    (p : IPSPoly n m) (hp : Has T p) (s : Finset (Fin n)) : ∃U,Ext T U (3*s.card) ∧ Has U (p+∑i∈s,X (Sum.inr (Sum.inr i))*q i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,by constructor <;> simp,by simpa using hp⟩
  | @insert i s fresh ih =>
    obtain ⟨U,tu,acc⟩:=ih
    obtain ⟨V,uv,z⟩:=emit U (.input (Sum.inr (Sum.inr i))) trivial
    obtain ⟨W,vw,mul⟩:=mul_nodes z (uv.keep (tu.keep (ready i)))
    obtain ⟨R,wr,res⟩:=add_nodes (vw.keep (uv.keep acc)) mul
    refine ⟨R,?_,?_⟩
    · have ext:=((tu.trans uv).trans vw).trans wr; rw [Finset.card_insert_of_notMem fresh]; convert ext using 1 <;> omega
    · change Has R ((p+∑j∈s,X (Sum.inr (Sum.inr j))*q j)+(X (Sum.inr (Sum.inr i))*q i)) at res
      rw [Finset.sum_insert fresh]; convert res using 1 <;> ac_rfl

theorem share_correction_source {n : ℕ} (m : ℕ) (Q : DAG (Fin n)) (hq : Q.outputs.length=n) :
    ∃T : DAG (IPSVar n m),∃o∈T.outputs,T.outputs=[o] ∧ dagPoly T o=correctionSource (m:=m) (fun i=>(dagOutputsPoly Q).getD i.val 0) ∧
      T.gates.length≤Q.gates.length+4*m+3*n+3 := by
  let ι : Fin n→IPSVar n m := Sum.inl
  let V:=ShareCorrectionDAG.relabel ι Q
  let q (i : Fin n) := rename ι ((dagOutputsPoly Q).getD i.val 0)
  have avail (i : Fin n) : Has V (q i) := by
    have ok : i.val<Q.outputs.length := by rw [hq]; exact i.isLt
    let o := Q.outputs[i.val]
    have ho : o<Q.gates.length := Q.outputsValid _ (List.getElem_mem ok)
    refine ⟨o,by simpa [V,ShareCorrectionDAG.relabel] using ho,?_⟩
    rw [ShareCorrectionDAG.relabel_poly]; unfold q dagOutputsPoly List.getD; rw [List.getElem?_map,List.getElem?_eq_getElem ok]; rfl
  let js:=List.ofFn (fun j : Fin m=>j)
  let tree : Expr (IPSVar n m):=.add .one (yTree js)
  have size : tree.size=4*m+3 := by dsimp only [tree,Expr.size]; rw [ySize]; simp [js]; omega
  have value : tree.poly=1+∏j : Fin m,(1+(X (Sum.inr (Sum.inl j)) : IPSPoly n m)) := by
    change 1+(yTree js).poly=_; rw [yValue]; simp [js,List.map_ofFn,List.prod_ofFn]
  obtain ⟨U,vu,hval⟩:=compile_into tree V
  obtain ⟨R,ur,i,hi,hpoly⟩:=appendZ q U (fun j=>vu.keep (avail j)) tree.poly hval Finset.univ
  let T : DAG (IPSVar n m):={R with outputs:=[i],outputsValid:=by simpa using hi}
  refine ⟨T,i,by simp [T],rfl,?_,?_⟩
  · change dagPoly R i=_; rw [hpoly,value]; rfl
  · have hv := vu.length; have hu:=ur.length; rw [size] at hv; simp only [Finset.card_fin] at hu
    have l : V.gates.length=Q.gates.length := by simp [V,ShareCorrectionDAG.relabel]
    change R.gates.length≤_; omega

end BooleanCorrectionIPSUniform.Construction

-- Source module: UniformDagEncoding
noncomputable section
namespace BooleanCorrectionIPSUniform.Construction

def wt {ι : Type*} (lab : ι→ℕ) : Gate ι→ℕ
  | .input i => lab i+1
  | .zero | .one => 0
  | .add a b | .mul a b => a+b+2

theorem fold_weight {α : Type*} (f : α→ℕ) (l : List α) (z : ℕ) : l.foldl (fun a x=>a+f x) z=z+(l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

theorem weight_bound {α : Type*} (f : α→ℕ) (l : List α) (B : ℕ) (h : ∀x∈l,f x≤B) : (l.map f).sum≤l.length*B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u:=h a (by simp); have v:=ih (fun x hx=>h x (by simp [hx])); simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem gates_le_bits {ι : Type*} [Fintype ι] (c : DAG ι) (lab : ι→ℕ) : c.gates.length≤dagEncodingBits c lab := by unfold dagEncodingBits; omega

theorem encoding_bound {ι : Type*} [Fintype ι] (c : DAG ι) (lab : ι→ℕ) (L : ℕ) (hlab : ∀v,lab v≤L) :
    dagEncodingBits c lab≤(L+2*c.gates.length+c.outputs.length+3)^2 := by
  let G:=c.gates.length; let O:=c.outputs.length
  have gw : ∀g∈c.gates,wt lab g≤L+2*G+2 := by
    intro g hg; obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hg
    have top:=c.referencesEarlier i hi; rw [List.getElem?_eq_getElem hi,eq] at top
    cases g with
    | input v => dsimp [wt]; have :=hlab v; omega
    | zero | one => simp [wt]
    | add a b | mul a b => change a < i ∧ b < i at top; change a+b+2≤L+2*c.gates.length+2; omega
  have ow : ∀o∈c.outputs,o+1≤G := fun o ho=>c.outputsValid o ho
  have wg:=weight_bound _ _ _ gw; have wo:=weight_bound _ _ _ ow
  have eq : dagEncodingBits c lab=G+O+(c.gates.map (wt lab)).sum+(c.outputs.map (fun o=>o+1)).sum := by
    change G+O+c.gates.foldl (fun z g=>z+wt lab g) 0+c.outputs.foldl (fun z o=>z+o+1) 0=_
    simp only [Nat.add_assoc,fold_weight,Nat.zero_add]
  rw [eq]; change _≤(L+2*G+O+3)^2
  have first : G+O+(c.gates.map (wt lab)).sum+(c.outputs.map (fun o=>o+1)).sum≤G+O+G*(L+2*G+2)+O*G := by dsimp only [G,O] at *; omega
  apply first.trans
  have bb : G≤L+2*G+2 := by omega
  calc _ ≤ G+O+G*(L+2*G+2)+O*(L+2*G+2) := Nat.add_le_add_left (Nat.mul_le_mul_left O bb) _
       _ = (G+O)*(L+2*G+3) := by ring
       _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

end BooleanCorrectionIPSUniform.Construction

-- Source module: UniformCnfProduct
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace BooleanCorrectionIPSUniform.Construction

private def prodTree {ι α : Type*} (f : α→Expr ι) : List α→Expr ι
  | []=>.one
  | a::l=>.mul (f a) (prodTree f l)

private theorem tree_value {ι α : Type*} (f : α→Expr ι) (l : List α) : (prodTree f l).poly=(l.map (fun v=>(f v).poly)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [prodTree,Expr.poly,ih]

private theorem tree_size {ι α : Type*} (f : α→Expr ι) (l : List α) (g : ℕ) (h : ∀a,(f a).size≤g) : (prodTree f l).size≤1+l.length*(g+1) := by
  induction l with
  | nil => simp [prodTree,Expr.size]
  | cons a l ih => simp only [prodTree,Expr.size,List.length_cons,Nat.succ_mul]; have :=h a; omega

private def literalTree {n : ℕ} (l : Literal n) : Expr (Fin n) := if l.2 then .add .one (.input l.1) else .input l.1
private def clauseTree {n : ℕ} (s : Finset (Literal n)) := prodTree literalTree s.toList
private def cnfTree {n : ℕ} (φ : CNF n) := prodTree (fun s=>.add .one (clauseTree (n:=n) s)) φ

private theorem clause_value {n : ℕ} (s : Finset (Literal n)) : (clauseTree s).poly=clausePolynomial s := by
  unfold clauseTree; rw [tree_value]; unfold clausePolynomial; rw [←Finset.prod_map_toList]; congr 2; funext l; cases l with | mk i pol => cases pol <;> rfl

private theorem cnf_value {n : ℕ} (φ : CNF n) : (cnfTree φ).poly=unsatProduct φ := by
  unfold cnfTree; rw [tree_value]; simp only [Expr.poly,clause_value]; unfold unsatProduct cnfPolynomial
  conv_lhs => rw [←List.ofFn_get φ,List.map_ofFn,List.prod_ofFn]
  rfl

private theorem cnf_size {n : ℕ} (φ : CNF n) : (cnfTree φ).size≤1+φ.length*(8*n+4) := by
  have lit (l : Literal n) : (literalTree l).size≤3 := by cases l with | mk i p => cases p <;> simp [literalTree,Expr.size]
  have cla (s : Finset (Literal n)) : (clauseTree s).size≤1+8*n := by
    have bound:=tree_size literalTree s.toList 3 lit
    have card : s.card≤n*2 := by simpa [Literal] using Finset.card_le_univ s
    rw [Finset.length_toList] at bound; change (prodTree literalTree s.toList).size≤1+8*n; omega
  apply tree_size (g:=8*n+3) (h:=?_); intro s; have :=cla s; change 1+(clauseTree s).size+1≤8*n+3; omega

theorem expr_degree {ι : Type*} (f : Expr ι) : f.poly.totalDegree≤f.size := by
  induction f with
  | input i => simp [Expr.poly,Expr.size]
  | one => simp [Expr.poly,Expr.size]
  | add x y a b => exact (totalDegree_add _ _).trans (by change max _ _≤x.size+y.size+1; omega)
  | mul x y a b => exact (totalDegree_mul _ _).trans (by change _≤x.size+y.size+1; omega)

theorem small_product_dag {n : ℕ} (φ : CNF n) : ∃P : DAG (Fin n),∃o∈P.outputs,
    dagPoly P o=unsatProduct φ ∧ P.outputs=[o] ∧ P.gates.length≤1+φ.length*(8*n+4) ∧ (dagPoly P o).totalDegree≤P.gates.length := by
  obtain ⟨P,o,ho,hp,hg,hout⟩:=Expr.compile (cnfTree φ)
  exact ⟨P,o,ho,hp.trans (cnf_value φ),hout,hg▸cnf_size φ,by rw [hp,hg]; exact expr_degree _⟩

end BooleanCorrectionIPSUniform.Construction

-- Source module: UniformCorrectionToIPS
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Construction

structure Bound where
  f : ℕ→ℕ
  k : ℕ
  c : ℕ
  ok : ∀b,1≤b→f b≤b^k*c

def Bound.X : Bound := ⟨id,1,1,by simp⟩
def Bound.num (a : ℕ) : Bound := ⟨fun _=>a,0,a,by simp⟩
def Bound.plus (u v : Bound) : Bound := ⟨fun b=>u.f b+v.f b,u.k+v.k,u.c+v.c,by
  intro b hb; rw [Nat.mul_add]; apply Nat.add_le_add
  · exact (u.ok b hb).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))
  · exact (v.ok b hb).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))⟩
def Bound.times (u v : Bound) : Bound := ⟨fun b=>u.f b*v.f b,u.k+v.k,u.c*v.c,by
  intro b hb; rw [pow_add]; calc
   _ ≤ (b^u.k*u.c)*(b^v.k*v.c) := Nat.mul_le_mul (u.ok b hb) (v.ok b hb)
   _ = _ := by ring⟩
def Bound.power (u : Bound) (k : ℕ) : Bound := ⟨fun b=>(u.f b)^k,u.k*k,u.c^k,by
  intro b hb; rw [pow_mul,←mul_pow]; exact Nat.pow_le_pow_left (u.ok b hb) k⟩

/-- The implication uses one copy of the complete multi-output correction circuit;
    its bounds charge the actual unary labels and all source placeholders. -/
theorem correction_implies_ips : UniformBooleanCorrectionExact → UniformCNFIPS := by
  rintro ⟨k,c,h⟩
  let x:=Bound.X
  let g:= (Bound.num 1).plus (x.times (((Bound.num 8).times x).plus (Bound.num 4)))
  let e:= ((x.plus ((Bound.num 2).times g)).plus (Bound.num 4)).power 2
  let d:= ((((x.plus e).plus g).plus (Bound.num 1)).power k).times (Bound.num c)
  let t:= ((d.plus ((Bound.num 7).times x)).plus (Bound.num 3))
  let s:= (((x.plus ((Bound.num 2).times t)).plus (Bound.num 4)).power 2)
  let z:=((x.plus d).plus (Bound.num 1)).plus s
  refine ⟨z.k,z.c,?_⟩; intro n φ hφ
  let b:=cnfEncodingBits φ+n+1
  have hb : 1≤b := by dsimp [b]; omega
  have hn : n≤b := by dsimp [b]; omega
  have hm : φ.length≤b := by dsimp [b,cnfEncodingBits]; omega
  obtain ⟨P,o,ho,hp,hout,hg,hdeg⟩:=small_product_dag φ
  have pg : P.gates.length≤g.f b := by
    change P.gates.length≤1+b*(8*b+4); exact hg.trans (Nat.add_le_add_left (Nat.mul_le_mul hm (by omega)) 1)
  have pe : dagEncodingBits P Fin.val≤e.f b := by
    apply (encoding_bound P Fin.val n (fun i=>i.isLt.le)).trans; rw [hout]; change (n+2*P.gates.length+1+3)^2≤(b+2*g.f b+4)^2; exact Nat.pow_le_pow_left (by omega) 2
  have arg : n+dagEncodingBits P Fin.val+(dagPoly P o).totalDegree+1≤b+e.f b+g.f b+1 := by omega
  have bounded : (n+dagEncodingBits P Fin.val+(dagPoly P o).totalDegree+1)^k*c≤d.f b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left arg k)
  have zero : BooleanZero (dagPoly P o) := hp ▸ unsatProduct_zero φ hφ
  obtain ⟨Q,qlen,identity,qdeg,qsize⟩:=h n P o ho zero
  let q (i : Fin n):=(dagOutputsPoly Q).getD i.val 0
  have eq : unsatProduct φ=∑i : Fin n,boolAxiom i*q i := hp ▸ identity
  obtain ⟨T,j,hj,outs,poly,length⟩:=share_correction_source φ.length Q qlen
  have sizeQ := (gates_le_bits Q Fin.val).trans (qsize.trans bounded)
  have tg : T.gates.length≤t.f b := by change T.gates.length≤d.f b+7*b+3; omega
  let lab : IPSVar n φ.length→ℕ := fun v => match v with
    | Sum.inl i => i.val+1
    | Sum.inr (Sum.inl j) => j.val+1
    | Sum.inr (Sum.inr i) => i.val+1
  have hlab : ∀v,lab v≤b := by
    intro v; rcases v with i|j|i
    · exact i.isLt.trans_le hn
    · exact j.isLt.trans_le hm
    · exact i.isLt.trans_le hn
  have te : dagEncodingBits T lab≤s.f b := by
    apply (encoding_bound T lab b hlab).trans; rw [outs]; change (b+2*T.gates.length+1+3)^2≤(b+2*t.f b+4)^2; exact Nat.pow_le_pow_left (by omega) 2
  have cert:=correct_source φ q eq
  refine ⟨T,j,⟨hj,?_,?_⟩,?_,?_⟩
  · rw [poly]; exact cert.1
  · rw [poly]; exact cert.2
  · apply le_trans _ (z.ok b hb); rw [poly]
    apply (correction_source_degree q (fun i=>(qdeg i).trans bounded)).trans
    change max φ.length (d.f b+1)≤b+d.f b+1+s.f b; omega
  · apply le_trans te; apply le_trans _ (z.ok b hb); change s.f b≤b+d.f b+1+s.f b; omega

end BooleanCorrectionIPSUniform.Construction

-- Source module: GateEquation
noncomputable section
namespace BooleanCorrectionIPSUniform.Wire
variable {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]

def applyGate (x : ι→R) (v : ℕ→R) : Gate ι→R
  | .input i=>x i | .zero=>0 | .one=>1 | .add i j=>v i+v j | .mul i j=>v i*v j
private def walk (x : ι→R) (gs : List (Gate ι)) (s : List R) := gs.foldl (fun l g=>l++[gateValue x l g]) s
private theorem later (x : ι→R) (gs : List (Gate ι)) (s : List R) : ∃t,walk x gs s=s++t := by
  induction gs generalizing s with
  | nil => exact ⟨[],by simp [walk]⟩
  | cons g gs ih => obtain ⟨t,h⟩:=ih (s++[gateValue x s g]); exact ⟨[gateValue x s g]++t,by simpa only [walk,List.foldl_cons,List.append_assoc] using h⟩
private theorem walk_len (x : ι→R) (gs : List (Gate ι)) (s : List R) : (walk x gs s).length=s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp [walk]
  | cons g gs ih => change (walk x gs (s++[_])).length=_; rw [ih]; simp; omega

theorem rule (P : DAG ι) (x : ι→R) (i : Fin P.gates.length) :
    dagOutput P x i=applyGate x (dagOutput P x) P.gates[i.val] := by
  let g:=P.gates[i.val]; let pre:=walk x (P.gates.take i.val) []
  have len : pre.length=i.val := by simp [pre,walk_len,Nat.min_eq_left i.isLt.le]
  have split : P.gates=P.gates.take i.val++g::P.gates.drop (i.val+1) := by simp [g,List.getElem_cons_drop]
  obtain ⟨t,ht⟩:=later x (P.gates.drop (i.val+1)) (pre++[gateValue x pre g])
  have vals : dagValues P x=pre++gateValue x pre g::t := by
    unfold dagValues; conv_lhs => rw [split]; simp only [List.foldl_append,List.foldl_cons]
    simpa only [pre,walk,List.append_assoc,List.singleton_append] using ht
  have here : dagOutput P x i.val=gateValue x pre g := by unfold dagOutput List.getD; rw [vals,←len,List.getElem?_append_right (by omega),Nat.sub_self]; rfl
  have earlier (j : ℕ) (h : j < i.val) : dagOutput P x j=pre.getD j 0 := by unfold dagOutput List.getD; rw [vals,List.getElem?_append_left (by omega)]
  have top:=P.referencesEarlier i.val i.isLt; rw [List.getElem?_eq_getElem i.isLt] at top
  rw [here]; change gateValue x pre g=applyGate x (dagOutput P x) g; change (match some g with | some (.add a b) | some (.mul a b)=>a < i.val ∧ b < i.val | _=>True) at top
  cases hg : g with
  | input _ | zero | one => rfl
  | add a b | mul a b => rw [hg] at top; simp only [gateValue,applyGate,earlier a top.1,earlier b top.2]

end BooleanCorrectionIPSUniform.Wire

-- Source module: TseitinFiniteCnf
noncomputable section
open MvPolynomial Classical
namespace BooleanCorrectionIPSUniform.Wire
abbrev Row := Fin 3→Bool
def bit (b : Bool) : F2 := if b then 1 else 0
private theorem bit_xor (a b : Bool) : bit (a ^^ b)=bit a+bit b := by cases a <;> cases b <;> decide
private theorem bit_and (a b : Bool) : bit (a && b)=bit a*bit b := by cases a <;> cases b <;> decide

def rowClause {N : ℕ} (s : Fin 3→Fin N) (r : Row) : Finset (Literal N) := Finset.univ.image (fun k=>(s k,!(r k)))
private theorem lit_eval {N : ℕ} (a : Fin N→Bool) (v : Fin N) (b : Bool) : eval (boolPoint a) (literalFalsity (v,!b))=if a v=b then 1 else 0 := by
  cases h:a v <;> cases b <;> simp [literalFalsity,boolPoint,h,CharTwo.add_self_eq_zero]

theorem row_eval {N : ℕ} (a : Fin N→Bool) (s : Fin 3→Fin N) (r : Row) :
    eval (boolPoint a) (clausePolynomial (rowClause s r))=if (∀k,a (s k)=r k) then 1 else 0 := by
  classical
  unfold clausePolynomial; rw [map_prod]; split
  · next h => apply Finset.prod_eq_one; intro l hl; obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hl; simp [lit_eval,h]
  · next h => push_neg at h; obtain ⟨k,hk⟩:=h; apply Finset.prod_eq_zero (Finset.mem_image_of_mem (fun k=>(s k,!(r k))) (Finset.mem_univ k)); simp [lit_eval,hk]

def good {n : ℕ} (g : Gate (Fin n)) (r : Row) : Bool :=
  match g with
  | .input _ => r 0 == r 1 | .zero=> !(r 0) | .one=> r 0
  | .add _ _=> r 0 == (r 1 ^^ r 2) | .mul _ _=>r 0 == (r 1 && r 2)

def slots {n G : ℕ} (j : Fin G) (g : Gate (Fin n)) : Fin 3→Fin (n+G) :=
  let w:=Fin.natAdd n j
  let prior (k : ℕ) := if h : k<G then Fin.natAdd n ⟨k,h⟩ else w
  match g with
  | .input i=>![w,Fin.castAdd G i,Fin.castAdd G i] | .zero | .one=>![w,w,w]
  | .add a b | .mul a b=>![w,prior a,prior b]

def clauses {n G : ℕ} (j : Fin G) (g : Gate (Fin n)) : CNF (n+G) :=
  ((Finset.univ.filter (fun r : Row => good g r=false)).toList).map (rowClause (slots j g))
def force {N : ℕ} (w : Fin N) : Finset (Literal N) := {(w,true)}
def tseitin {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) : CNF (n+P.gates.length) :=
  force (Fin.natAdd n o)::(List.ofFn (fun j : Fin P.gates.length=>clauses j P.gates[j.val])).flatten

private theorem gate_mem {n : ℕ} (P : DAG (Fin n)) (o j : Fin P.gates.length) (r : Row) (bad : good P.gates[j.val] r=false) :
    rowClause (slots j P.gates[j.val]) r∈tseitin P o := by
  classical
  apply List.mem_cons_of_mem; apply List.mem_flatten.mpr; refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  apply List.mem_map.mpr; exact ⟨r,by simp [bad],rfl⟩

private theorem consistency {n : ℕ} (P : DAG (Fin n)) (a : Fin (n+P.gates.length)→Bool)
    (rules : ∀j : Fin P.gates.length,good P.gates[j.val] (a ∘ slots j P.gates[j.val])=true) :
    ∀j : Fin P.gates.length,bit (a (Fin.natAdd n j))=eval (boolPoint (fun k=>a (Fin.castAdd _ k))) (dagPoly P j.val) := by
  suffices ∀k,∀h : k<P.gates.length,bit (a (Fin.natAdd n ⟨k,h⟩))=eval (boolPoint (fun i=>a (Fin.castAdd _ i))) (dagPoly P k) by intro j; exact this _ _
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk; let j : Fin P.gates.length:=⟨k,hk⟩
    have hr:=rules j; have top:=P.referencesEarlier k hk; rw [List.getElem?_eq_getElem hk] at top
    have rule' :=rule P (fun i=>X i : Fin n→Poly (Fin n)) j
    change dagPoly P k=applyGate (fun i=>X i) (dagPoly P) P.gates[k] at rule'
    rw [rule']; change good P.gates[k] (a ∘ slots j P.gates[k])=true at hr
    cases hg : P.gates[k] with
    | zero => simp [hg,good,slots,Function.comp_def] at hr; simp [applyGate,bit,j,hr] at *
    | one => simp [hg,good,slots,Function.comp_def] at hr; simp [applyGate,bit,j,hr] at *
    | input l => simp [hg,good,slots,Function.comp_def] at hr; change bit (a (Fin.natAdd n j))=_; rw [hr]; simp [applyGate,boolPoint,bit]
    | add l r | mul l r =>
      rw [hg] at top; have hl : l<k :=top.1; have hb : r<k:=top.2; have hl' :=lt_trans hl hk; have hb' :=lt_trans hb hk
      simp [hg,good,slots,Function.comp_def,hl',hb'] at hr
      change bit (a (Fin.natAdd n j))=_; rw [hr]; simp only [applyGate,bit_xor,bit_and,map_add,map_mul]
      congr 1 <;> first | exact ih l hl hl' | exact ih r hb hb'

private theorem clause_index {N : ℕ} {φ : CNF N} {C : Finset (Literal N)} (hC : C∈φ) {a : Fin N→Bool} (h : eval (boolPoint a) (clausePolynomial C)=1) :
    ∃j : Fin φ.length,eval (boolPoint a) (cnfPolynomial φ j)=1 := by obtain ⟨k,hk,eq⟩:=List.mem_iff_getElem.mp hC; exact ⟨⟨k,hk⟩,by simpa [cnfPolynomial,List.get_eq_getElem,eq] using h⟩

theorem tseitin_unsat {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) (hz : BooleanZero (dagPoly P o.val)) : CNFUnsatisfiable (tseitin P o) := by
  classical
  intro a; by_cases ok : ∀j : Fin P.gates.length,good P.gates[j.val] (a ∘ slots j P.gates[j.val])=true
  · have h:=(consistency P a ok o).trans (hz _); have b : a (Fin.natAdd n o)=false := by cases hb:a (Fin.natAdd n o) <;> simp [bit,hb] at *
    apply clause_index (List.mem_cons_self); simp [force,clausePolynomial,literalFalsity,boolPoint,b]
  · push_neg at ok; obtain ⟨j,bad⟩:=ok
    apply clause_index (gate_mem P o j _ (by simpa using bad)); simp [row_eval,Function.comp_def]

theorem origin {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) (C : Finset (Literal (n+P.gates.length))) :
    C∈tseitin P o ↔ C=force (Fin.natAdd n o) ∨ ∃j : Fin P.gates.length,∃r : Row,good P.gates[j.val] r=false ∧ C=rowClause (slots j P.gates[j.val]) r := by
  classical
  constructor
  · intro h; rcases List.mem_cons.mp h with hu|hg
    · exact Or.inl hu
    · obtain ⟨w,hw,hC⟩:=List.mem_flatten.mp hg; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hw
      obtain ⟨r,hr,eq⟩:=List.mem_map.mp hC; exact Or.inr ⟨j,r,by simpa using hr,eq.symm⟩
  · rintro (rfl|⟨j,r,bad,rfl⟩); exact List.mem_cons_self; exact gate_mem _ _ _ _ bad

theorem width {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) (C) (h : C∈tseitin P o) : C.card≤3 := by
  rcases (origin P o C).mp h with rfl|⟨j,r,_,rfl⟩
  · simp [force]
  · exact (Finset.card_image_le).trans (by simp)

theorem length_bound {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) : (tseitin P o).length≤1+8*P.gates.length := by
  classical
  have hs (j : Fin P.gates.length) : (clauses j P.gates[j.val]).length≤8 := by
    change (List.map _ _).length≤_; rw [List.length_map,Finset.length_toList]
    refine (Finset.card_le_univ _).trans ?_; simp [Row,Fintype.card_fun]
  have listb (l : List (Fin P.gates.length)) : (l.flatMap (fun j=>clauses j P.gates[j.val])).length≤8*l.length := by
    induction l with
    | nil=>simp
    | cons a l ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; have:=hs a; omega
  let js := List.ofFn (fun j : Fin P.gates.length=>j)
  have eq : (List.ofFn (fun j : Fin P.gates.length=>clauses j P.gates[j.val])).flatten=js.flatMap (fun j=>clauses j P.gates[j.val]) := by simp [js,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have b:=listb js; rw [show js.length=P.gates.length by simp [js]] at b
  change (List.ofFn (fun j : Fin P.gates.length=>clauses j P.gates[j.val])).flatten.length+1≤1+8*P.gates.length; rw [eq]; omega

theorem encoding_size {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) :
    cnfEncodingBits (tseitin P o)≤(n+P.gates.length)+(1+8*P.gates.length)+(1+8*P.gates.length)*(1+3*(n+P.gates.length+2)) := by
  let φ:=tseitin P o; let N:=n+P.gates.length
  let f (c : Finset (Literal N)):=1+(c.toList.map (fun l=>l.1.val+2)).sum
  have cf (c : Finset (Literal N)) (hc : c∈φ) : f c≤1+3*(N+2) := by
    apply Nat.add_le_add_left
    have h:=Construction.weight_bound (fun l : Literal N=>l.1.val+2) c.toList (N+2) (fun x _=>by have :=x.1.isLt; omega)
    exact h.trans (Nat.mul_le_mul_right _ (by simpa using width _ _ _ hc))
  have eq : cnfEncodingBits φ=N+φ.length+(φ.map f).sum := by
    simp only [cnfEncodingBits,N,f,Nat.add_assoc,Construction.fold_weight,Nat.zero_add]
  rw [eq]; have b:=length_bound P o
  exact Nat.add_le_add (Nat.add_le_add_left b _) ((Construction.weight_bound _ _ _ cf).trans (Nat.mul_le_mul_right _ b))

end BooleanCorrectionIPSUniform.Wire

-- Source module: HomLiftCore
noncomputable section
namespace BooleanCorrectionIPSUniform.HomLift
open MvPolynomial

variable {ι : Type*}

/-- Homogeneous projection preserves addition, the operation used by the lifted
component table at every addition gate. -/
theorem component_add (p q : Poly ι) (n : ℕ) :
    homogeneousComponent n (p + q) =
      homogeneousComponent n p + homogeneousComponent n q := by
  exact (homogeneousComponent n).map_add p q

theorem component_zero (n : ℕ) :
    homogeneousComponent n (0 : Poly ι) = 0 := by
  exact (homogeneousComponent n).map_zero

theorem component_one (n : ℕ) :
    homogeneousComponent n (1 : Poly ι) = if n = 0 then 1 else 0 := by
  simpa using (homogeneousComponent_of_mem (m := n) (n := 0) (p := (1 : Poly ι))
    (isHomogeneous_one ι F2))

theorem component_input (i : ι) (n : ℕ) :
    homogeneousComponent n (X i : Poly ι) = if n = 1 then X i else 0 := by
  simpa using (homogeneousComponent_of_mem (m := n) (n := 1) (p := (X i : Poly ι))
    (isHomogeneous_X F2 i))

/-! The product projection is the standard convolution from the graded direct sum. -/

theorem component_mul (p q : Poly ι) (n : ℕ) :
    homogeneousComponent n (p * q) =
      ∑ i ∈ Finset.range (n + 1),
        homogeneousComponent i p * homogeneousComponent (n - i) q := by
  classical
  let A:=homogeneousSubmodule ι F2
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  have proj (v : Poly ι) (i : ℕ) : ((DirectSum.decompose A v i : A i) : Poly ι)=homogeneousComponent i v :=
    MvPolynomial.decomposition.decompose'_apply v i
  rw [←proj (p*q),DirectSum.decompose_mul,DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [proj]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n

theorem recover (p : Poly ι) {d : ℕ} (hp : p.totalDegree≤d) :
    (∑i∈Finset.range (d+1),homogeneousComponent i p)=p := by
  calc
    _ = ∑i∈Finset.range (p.totalDegree+1),homogeneousComponent i p := by
        symm; apply Finset.sum_subset (Finset.range_mono (by omega)); intro j _ h
        apply homogeneousComponent_eq_zero; simp only [Finset.mem_range,not_lt] at h; omega
    _ = _ := sum_homogeneousComponent p

theorem source_gate_component (values : List (Poly ι)) (g : Gate ι) (n : ℕ) :
    homogeneousComponent n (gateValue (fun i : ι => (X i : Poly ι)) values g) =
      match g with
      | .input i => if n = 1 then X i else 0
      | .zero => 0
      | .one => if n = 0 then 1 else 0
      | .add a b => homogeneousComponent n (values.getD a 0) + homogeneousComponent n (values.getD b 0)
      | .mul a b => homogeneousComponent n (values.getD a 0 * values.getD b 0) := by
  cases g with
  | input i => exact component_input i n
  | zero => simp [gateValue, component_zero]
  | one => simp [gateValue, component_one]
  | add a b => simp [gateValue, component_add]
  | mul a b => rfl

end BooleanCorrectionIPSUniform.HomLift

-- Source module: HomLiftBuilder
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.HomLift
open Construction.Expr
variable {ι : Type*}

def Small (T : DAG ι) (d : ℕ) : Prop := ∀i,i<T.gates.length→(dagPoly T i).totalDegree≤d
structure More (T U : DAG ι) (d c : ℕ) : Prop where
  cost : U.gates.length≤T.gates.length+c
  keep : ∀{p},Has T p→Has U p
  small : Small T d→Small U d

theorem More.refl (T : DAG ι) (d : ℕ) : More T T d 0 := ⟨by simp,id,id⟩
theorem More.widen {T U : DAG ι} {d c c' : ℕ} (e : More T U d c) (h : c≤c') : More T U d c' := ⟨e.cost.trans (Nat.add_le_add_left h _),e.keep,e.small⟩
theorem More.thenDo {T U V : DAG ι} {d c b : ℕ} (e : More T U d c) (f : More U V d b) : More T V d (c+b) := by
  refine ⟨?_,fun h=>f.keep (e.keep h),fun s=>f.small (e.small s)⟩; have:=e.cost; have:=f.cost; omega

def Built (T : DAG ι) (d c : ℕ) (p : Poly ι) := ∃U, More T U d c ∧ Has U p

theorem Built.widen {T : DAG ι} {d b c : ℕ} {p : Poly ι} (e : Built T d b p) (h : b≤c) : Built T d c p := by
  obtain ⟨U,m,hp⟩:=e; exact ⟨U,m.widen h,hp⟩
theorem existing {T : DAG ι} {p : Poly ι} (hp : Has T p) (d : ℕ) : Built T d 0 p := ⟨T,More.refl _ _,hp⟩

theorem safe_emit (T : DAG ι) (g : Gate ι) (legal : ok T.gates.length g) {d : ℕ}
    (deg : (gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g : Poly ι).totalDegree≤d) :
    Built T d 1 (gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g) := by
  obtain ⟨U,e,ev⟩:=emit_last T g legal
  refine ⟨U,⟨e.length.le,fun h=>e.keep h,?_⟩,T.gates.length,by rw [e.length]; omega,ev⟩
  intro h i hi; by_cases inT : i<T.gates.length
  · rw [e.stable _ inT]; exact h _ inT
  · have := e.length; have eq : i=T.gates.length := by omega
    rw [eq,ev]; exact deg

theorem put_add {T : DAG ι} {p q : Poly ι} {d : ℕ} (hp : Has T p) (hq : Has T q) (deg : (p+q).totalDegree≤d) : Built T d 1 (p+q) := by
  obtain ⟨i,hi,rfl⟩:=hp; obtain ⟨j,hj,rfl⟩:=hq; exact safe_emit T (.add i j) ⟨hi,hj⟩ deg

theorem put_mul {T : DAG ι} {p q : Poly ι} {d : ℕ} (hp : Has T p) (hq : Has T q) (deg : (p*q).totalDegree≤d) : Built T d 1 (p*q) := by
  obtain ⟨i,hi,rfl⟩:=hp; obtain ⟨j,hj,rfl⟩:=hq; exact safe_emit T (.mul i j) ⟨hi,hj⟩ deg

theorem batch (T : DAG ι) (d K cost : ℕ) (f : ℕ→Poly ι)
    (make : ∀j<K,∀U : DAG ι,(∀p,Has T p→Has U p)→Built U d cost (f j)) :
    ∃U,More T U d (K*cost) ∧ ∀j<K,Has U (f j) := by
  suffices ∀k≤K,∃U,More T U d (k*cost) ∧ ∀j<k,Has U (f j) from this K le_rfl
  intro k; induction k with
  | zero => intro _; exact ⟨T,by simpa using More.refl T d,by simp⟩
  | succ k ih =>
    intro hk; obtain ⟨U,e,ha⟩:=ih (by omega); obtain ⟨V,z,hf⟩:=make k hk U (fun _ h=>e.keep h)
    refine ⟨V,by simpa [Nat.succ_mul] using e.thenDo z,?_⟩; intro i hi
    by_cases eq : i=k; simpa [eq] using hf; exact z.keep (ha i (by omega))

theorem sumFrom (T : DAG ι) (d K cost : ℕ) (f : ℕ→Poly ι) (degs : ∀j<K,(f j).totalDegree≤d)
    (make : ∀j<K,∀U : DAG ι,(∀p,Has T p→Has U p)→Built U d cost (f j)) :
    Built T d (1+K*(cost+1)) (∑j∈Finset.range K,f j) := by
  suffices ∀k≤K,Built T d (1+k*(cost+1)) (∑j∈Finset.range k,f j) from this K le_rfl
  intro k; induction k with
  | zero => intro _; simpa [gateValue] using (safe_emit T .zero trivial (d:=d) (by simp [gateValue]))
  | succ k ih =>
    intro hk; obtain ⟨U,e,ha⟩:=ih (by omega); obtain ⟨V,z,hf⟩:=make k hk U (fun _ h=>e.keep h)
    have bound : (∑j∈Finset.range k,f j).totalDegree≤d := totalDegree_finsetSum_le (fun i h=>degs i (by have :=Finset.mem_range.mp h; omega))
    obtain ⟨W,v,hw⟩:=put_add (z.keep ha) hf ((totalDegree_add _ _).trans (max_le bound (degs k hk)))
    refine ⟨W,?_,by rwa [Finset.sum_range_succ]⟩
    apply ((e.thenDo z).thenDo v).widen; rw [Nat.succ_mul]; omega

end BooleanCorrectionIPSUniform.HomLift

-- Source module: CorrectionVector
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr
variable {β : Type*} {m : ℕ}

def rep (F : Fin m→Poly β) (T : DAG β) (value : Poly β) (bound : ℕ) : Prop :=
  ∃q : Fin m→Poly β,value=∑i,F i*q i ∧ ∀i,Has T (q i) ∧ (q i).totalDegree≤bound

theorem rep_push {F : Fin m→Poly β} {T U : DAG β} {v : Poly β} {b d c b' : ℕ} (h : rep F T v b) (e : More T U d c) (le : b≤b') : rep F U v b' := by
  obtain ⟨q,eq,r⟩:=h; exact ⟨q,eq,fun i=>⟨e.keep (r i).1,(r i).2.trans le⟩⟩

theorem vector (T : DAG β) (d cost : ℕ) (f : Fin m→Poly β)
    (make : ∀i,∀U : DAG β,(∀p,Has T p→Has U p)→Built U d cost (f i)) :
    ∃U,More T U d (m*cost) ∧ ∀i,Has U (f i) := by
  let g (j : ℕ):=if h : j<m then f ⟨j,h⟩ else 0
  obtain ⟨U,e,all⟩:=batch T d m cost g (by intro j hj; simpa only [g,dif_pos hj] using make ⟨j,hj⟩)
  exact ⟨U,e,fun j=>by simpa only [g,dif_pos j.isLt] using all j j.isLt⟩

theorem rep_zero {F : Fin m→Poly β} {T : DAG β} {b : ℕ} (h : Has T 0) : rep F T 0 b := ⟨fun _=>0,by simp,fun _=>⟨h,by simp⟩⟩

theorem rep_add {F : Fin m→Poly β} {T : DAG β} {p q : Poly β} {b d : ℕ}
    (pR : rep F T p b) (qR : rep F T q b) (bd : b≤d) : ∃U,More T U d m ∧ rep F U (p+q) b := by
  obtain ⟨u,hu,up⟩:=pR; obtain ⟨v,hv,vp⟩:=qR
  have deg (i : Fin m) : (u i+v i).totalDegree≤b := (totalDegree_add _ _).trans (max_le (up i).2 (vp i).2)
  obtain ⟨U,e,h⟩:=vector T d 1 (fun i=>u i+v i) (fun i U keep=>put_add (keep _ (up i).1) (keep _ (vp i).1) ((deg i).trans bd))
  exact ⟨U,by simpa using e,_,by simp [hu,hv,mul_add,Finset.sum_add_distrib],fun i=>⟨h i,deg i⟩⟩

theorem rep_mix {F : Fin m→Poly β} {T : DAG β} {r s p q : Poly β} {a b d : ℕ}
    (hr : Has T r) (hs : Has T s) (dr : r.totalDegree≤a) (ds : s.totalDegree≤a)
    (pR : rep F T p b) (qR : rep F T q b) (bd : a+b≤d) : ∃U,More T U d (m*3) ∧ rep F U (r*p+s*q) (a+b) := by
  obtain ⟨u,hu,up⟩:=pR; obtain ⟨v,hv,vp⟩:=qR
  have l (i : Fin m) : (r*u i).totalDegree≤a+b := (totalDegree_mul _ _).trans (Nat.add_le_add dr (up i).2)
  have g (i : Fin m) : (s*v i).totalDegree≤a+b := (totalDegree_mul _ _).trans (Nat.add_le_add ds (vp i).2)
  have deg (i : Fin m) : (r*u i+s*v i).totalDegree≤a+b := (totalDegree_add _ _).trans (max_le (l i) (g i))
  obtain ⟨U,e,h⟩:=vector T d 3 (fun i=>r*u i+s*v i) (by
    intro i V keep; obtain ⟨A,ea,hA⟩:=put_mul (keep _ hr) (keep _ (up i).1) ((l i).trans bd)
    obtain ⟨B,eb,hB⟩:=put_mul (ea.keep (keep _ hs)) (ea.keep (keep _ (vp i).1)) ((g i).trans bd)
    obtain ⟨C,ec,hC⟩:=put_add (eb.keep hA) hB ((deg i).trans bd)
    exact ⟨C,(ea.thenDo eb).thenDo ec,hC⟩)
  refine ⟨U,e,_,?_,fun i=>⟨h i,deg i⟩⟩; rw [hu,hv,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring

end BooleanCorrectionIPSUniform.Difference

-- Source module: LocalClauseOps
noncomputable section
open Classical MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open Wire HomLift Construction.Expr
variable {β : Type*} {N m : ℕ}

def pbit (b : Bool) : Poly β := if b then 1 else 0
def valLit (x : Fin N→Poly β) (l : Literal N) : Poly β := if l.2 then 1+x l.1 else x l.1
def valClause (x : Fin N→Poly β) (C : Finset (Literal N)) : Poly β := ∏l∈C,valLit x l

theorem aeval_clause (x : Fin N→Poly β) (C : Finset (Literal N)) : aeval x (clausePolynomial C)=valClause x C := by
  unfold clausePolynomial valClause; rw [map_prod]; apply Finset.prod_congr rfl; intro l _; rcases l with ⟨v,b⟩; cases b <;> simp [valLit,literalFalsity]

theorem lit_deg (x : Fin N→Poly β) (d : ℕ) (deg : ∀i,(x i).totalDegree≤d) (l : Literal N) : (valLit x l).totalDegree≤d := by
  unfold valLit; split; exact (totalDegree_add _ _).trans (max_le (by simp) (deg _)); exact deg _

theorem clause_deg (x : Fin N→Poly β) (d : ℕ) (deg : ∀i,(x i).totalDegree≤d) (C : Finset (Literal N)) : (valClause x C).totalDegree≤C.card*d := by
  refine (totalDegree_finsetProd ..).trans ?_; simpa using (Finset.sum_le_sum (s:=C) (g:=fun _=>d) (fun l _=>lit_deg x d deg l))

theorem build_clause (T : DAG β) (x : Fin N→Poly β) (d cap : ℕ) (deg : ∀i,(x i).totalDegree≤d)
    (ready : ∀i,Has T (x i)) (one : Has T 1) (dc : d≤cap) (C : Finset (Literal N)) (hc : C.card*d≤cap) : Built T cap (2*C.card) (valClause x C) := by
  induction C using Finset.induction_on with
  | empty => simpa [valClause] using existing one cap
  | @insert l C fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,Nat.succ_mul] at hc; obtain ⟨U,e,h⟩:=ih (by omega)
    have leaf : Built U cap 1 (valLit x l) := by unfold valLit; split; exact put_add (e.keep one) (e.keep (ready _)) ((totalDegree_add _ _).trans (max_le (by simp) ((deg _).trans dc))); exact (existing (e.keep (ready _)) cap).widen (by omega)
    obtain ⟨V,f,hv⟩:=leaf
    have hd := (totalDegree_mul (valLit x l) (valClause x C)).trans (Nat.add_le_add (lit_deg x d deg l) (clause_deg x d deg C))
    obtain ⟨W,g,hw⟩:=put_mul (d:=cap) hv (f.keep h) (hd.trans (by omega))
    refine ⟨W,((e.thenDo f).thenDo g).widen (by rw [Finset.card_insert_of_notMem fresh]; omega),?_⟩
    simpa only [valClause,Finset.prod_insert fresh] using hw

theorem rep_scale {F : Fin m→Poly β} {T : DAG β} {r p : Poly β} {a b cap : ℕ}
    (hr : Has T r) (dr : r.totalDegree≤a) (hp : rep F T p b) (bound : a+b≤cap) : ∃U,More T U cap m ∧ rep F U (r*p) (a+b) := by
  obtain ⟨u,hu,uz⟩:=hp; have deg (i : Fin m) := (totalDegree_mul r (u i)).trans (Nat.add_le_add dr (uz i).2)
  obtain ⟨U,e,h⟩:=vector T cap 1 (fun i=>r*u i) (fun i U keep=>put_mul (keep _ hr) (keep _ (uz i).1) ((deg i).trans bound))
  refine ⟨U,by simpa using e,_,?_,fun i=>⟨h i,deg i⟩⟩; rw [hu,Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

theorem bulk (T : DAG β) (cap k c : ℕ) (P : DAG β→Fin k→Prop)
    (transport : ∀{U V g},More U V cap g→∀j,P U j→P V j)
    (mk' : ∀j : Fin k,∀U g,More T U cap g→∃V,More U V cap c ∧ P V j) : ∃U,More T U cap (k*c) ∧ ∀j,P U j := by
  have go (r : ℕ) (hr : r≤k) : ∃U,More T U cap (r*c) ∧ ∀j : Fin k,j.val<r→P U j := by
    induction r with
    | zero=>exact ⟨T,by simpa using More.refl T cap,by simp⟩
    | succ r ih=>
      obtain ⟨U,e,all⟩:=ih (by omega); obtain ⟨V,z,h⟩:=mk' ⟨r,hr⟩ U _ e
      refine ⟨V,by simpa only [Nat.succ_mul] using e.thenDo z,?_⟩; intro j hj
      by_cases eq : j.val=r
      · have ej : j=(⟨r,hr⟩ : Fin k) := Fin.ext eq; simpa only [ej] using h
      · exact transport z _ (all j (by omega))
  obtain ⟨U,e,h⟩:=go k le_rfl; exact ⟨U,e,fun i=>h i i.isLt⟩

/-- Multiplying a row product by the complementary value at any one slot factors
    through the Boolean axiom of that same wire, even when its two inputs coincide. -/
theorem row_factor (s : Fin 3→Fin N) (r : Row) (x : Fin N→Poly β) (k : Fin 3) :
    valClause x (rowClause s r)*(x (s k)+pbit (r k))=
    valClause x ((rowClause s r).erase (s k,!(r k)))*((x (s k))^2+x (s k)) := by
  let l : Literal N:=(s k,!(r k)); have hl : l∈rowClause s r := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hf : valLit x l*(x (s k)+pbit (r k))=(x (s k))^2+x (s k) := by
    cases h:r k <;> simp [valLit,pbit,l,h] <;> ring
  unfold valClause; rw [←Finset.prod_erase_mul (rowClause s r) (valLit x) hl,mul_assoc,hf]

end BooleanCorrectionIPSUniform.Difference

-- Source module: LocalGateRows
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open Wire HomLift Construction.Expr
variable {β : Type*} {n N m : ℕ}

def gateOp (g : Gate (Fin n)) (v w : Poly β) : Poly β := match g with
  | .input _=>v | .zero=>0 | .one=>1 | .add _ _=>v+w | .mul _ _=>v*w

def shadow (P : DAG (Fin n)) : Fin (n+P.gates.length)→Poly (Fin n) := Fin.addCases (fun i=>X i) (fun j=>dagPoly P j.val)

theorem shadow_rule (P : DAG (Fin n)) (j : Fin P.gates.length) :
    let g:=P.gates[j.val]; let s:=slots j g; let x:=shadow P
    x (s 0)=gateOp g (x (s 1)) (x (s 2)) := by
  dsimp only; have h:=rule P (fun i=>X i : Fin n→Poly (Fin n)) j
  change dagPoly P j.val=applyGate (fun i=>X i) (dagPoly P) P.gates[j.val] at h
  have top:=P.referencesEarlier j.val j.isLt; rw [List.getElem?_eq_getElem j.isLt] at top
  cases hg:P.gates[j.val] with
  | input i | zero | one => simpa [hg,shadow,slots,gateOp,applyGate] using h
  | add a b | mul a b =>
    rw [hg] at top; have ha:=lt_trans top.1 j.isLt; have hb:=lt_trans top.2 j.isLt
    have onWire (k : ℕ) (hk : k<P.gates.length) : shadow P (⟨n+k,by omega⟩ : Fin (n+P.gates.length))=dagPoly P k :=
      Fin.addCases_right (motive:=fun _=>Poly (Fin n)) (left:=fun i=>X i) (right:=fun u=>dagPoly P u.val) (⟨k,hk⟩ : Fin P.gates.length)
    simp [slots,gateOp,ha,hb]
    rw [show shadow P (Fin.natAdd n j)=dagPoly P j.val from Fin.addCases_right j,onWire _ ha,onWire _ hb]
    simpa only [hg,applyGate] using h

private def L (g : Gate (Fin n)) (v : Poly β) : Poly β := match g with
  | .input _ | .add _ _=>1 | .mul _ _=>v | _=>0
private def R (g : Gate (Fin n)) (v : Poly β) : Poly β := match g with
  | .add _ _=>1 | .mul _ _=>v | _=>0

private theorem diff_op (g : Gate (Fin n)) (x y u v : Poly β) :
    gateOp g x y+gateOp g u v=L g v*(x+u)+R g x*(y+v) := by
  cases g <;> simp [gateOp,L,R,CharTwo.add_self_eq_zero] <;> first | ac_rfl | (ring_nf; simp [CharTwo.two_eq_zero])
private theorem bad_one (g : Gate (Fin n)) (r : Row) (bad : good g r=false) :
    (pbit (r 0) : Poly β)+gateOp g (pbit (r 1)) (pbit (r 2))=1 := by
  cases g <;> cases h:r 0 <;> cases u:r 1 <;> cases v:r 2 <;> simp [good,h,u,v,pbit,gateOp,CharTwo.add_self_eq_zero] at *

/-- The proof only uses that each of the three slot literals occurs in C;
    it never treats the finite-set clause as a multiset. -/
theorem build_gate_row (g : Gate (Fin n)) (s : Fin 3→Fin N) (r : Row) (x : Fin N→Poly β) (F : Fin m→Poly β) (T : DAG β) (d b cap : ℕ)
    (goodx : x (s 0)=gateOp g (x (s 1)) (x (s 2))) (bad : good g r=false)
    (ready : ∀v,Has T (x v)) (degs : ∀v,(x v).totalDegree≤d) (one : Has T 1) (zero : Has T 0)
    (ax : ∀v,rep F T ((x v)^2+x v) b) (capok : b+4*d≤cap) :
    ∃U,More T U cap (24+7*m) ∧ Has U (valClause x (rowClause s r)) ∧ rep F U (valClause x (rowClause s r)) (b+4*d) := by
  let C:=rowClause s r; let v (k : Fin 3):=x (s k); let kbit (k : Fin 3):=(pbit (r k) : Poly β); let z:=valClause x C
  let t (k : Fin 3):=z*(v k+kbit k)
  have card : C.card≤3 := Finset.card_image_le.trans (by simp)
  have delta (k : Fin 3) (U : DAG β) (c : ℕ) (e : More T U cap c) : ∃V,More U V cap (6+m) ∧ rep F V (t k) (3*d+b) := by
    let E:=C.erase (s k,!(r k)); have ec : E.card≤3 := (Finset.card_le_card (Finset.erase_subset ..)).trans card
    have cost := Nat.mul_le_mul_right d ec
    obtain ⟨A,l,h⟩:=build_clause U x d cap degs (fun v=>e.keep (ready v)) (e.keep one) (by omega) E (by omega)
    obtain ⟨V,f,o⟩:=rep_scale h ((clause_deg x d degs E).trans cost) (rep_push (ax (s k)) (e.thenDo l) (le_refl b)) (by omega : 3*d+b≤cap)
    refine ⟨V,(l.thenDo f).widen (by omega),?_⟩; change rep F V (valClause x C*(x (s k)+pbit (r k))) _; rw [row_factor s r x k]; exact o
  obtain ⟨U,e,parts⟩:=bulk T cap 3 (6+m) (fun U k=>rep F U (t k) (3*d+b)) (fun q k h=>rep_push h q le_rfl) delta
  have hc : Has U (kbit 2) := by cases h:r 2 <;> simp [kbit,pbit,h,e.keep zero,e.keep one]
  have dh : (kbit 2).totalDegree≤d := by cases h:r 2 <;> simp [kbit,pbit,h]
  have hl : Has U (L g (kbit 2)) := by cases g <;> simp [L,hc,e.keep zero,e.keep one]
  have hr : Has U (R g (v 1)) := by cases g <;> simp [R,e.keep zero,e.keep one,e.keep (ready (s 1)),v]
  have dl : (L g (kbit 2)).totalDegree≤d := by cases g <;> simp [L,dh]
  have dr : (R g (v 1)).totalDegree≤d := by cases g <;> simp [R,v,degs]
  obtain ⟨V,f,mx⟩:=rep_mix hl hr dl dr (parts 1) (parts 2) (by omega : d+(3*d+b)≤cap)
  have localEq : t 0+(L g (kbit 2)*t 1+R g (v 1)*t 2)=z := by
    calc _ = z*((v 0+kbit 0)+(L g (kbit 2)*(v 1+kbit 1)+R g (v 1)*(v 2+kbit 2))) := by dsimp only [t]; ring
         _ = z*((v 0+gateOp g (v 1) (v 2))+(kbit 0+gateOp g (kbit 1) (kbit 2))) := by rw [←diff_op]; ring
         _ = z := by rw [show v 0=gateOp g (v 1) (v 2) from goodx,CharTwo.add_self_eq_zero,bad_one g r bad,zero_add,mul_one]
  obtain ⟨W,h,row⟩:=rep_add (rep_push (parts 0) f (by omega : 3*d+b≤d+(3*d+b))) mx (by omega : d+(3*d+b)≤cap)
  rw [localEq] at row
  obtain ⟨Y,l,hZ⟩:=build_clause W x d cap degs (fun i=>h.keep (f.keep (e.keep (ready i)))) (h.keep (f.keep (e.keep one))) (by omega) C ((Nat.mul_le_mul_right _ card).trans (by omega))
  exact ⟨Y,(((e.thenDo f).thenDo h).thenDo l).widen (by omega),hZ,rep_push row l (by omega)⟩

end BooleanCorrectionIPSUniform.Difference

-- Source module: GateDifferenceSweep
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire
variable {α β : Type*} {m : ℕ}

/-- `A` and `B` are actual wire values of the same DAG under two substitutions.
    The coefficient degrees grow additively by at most M per gate, not by unrolling it. -/
theorem sweep (P : DAG α) (T : DAG β) (F : Fin m→Poly β) (a b : α→Poly β) (A B : ℕ→Poly β) (s M : ℕ)
    (recA : ∀j : Fin P.gates.length,A j.val=applyGate a A P.gates[j.val])
    (recB : ∀j : Fin P.gates.length,B j.val=applyGate b B P.gates[j.val])
    (wires : ∀j<P.gates.length,Has T (A j) ∧ Has T (B j) ∧ (A j).totalDegree≤M ∧ (B j).totalDegree≤M)
    (start : ∀i : α,rep F T (a i+b i) s) (z : Has T 0) :
    ∃U,More T U (s+P.gates.length*M) (P.gates.length*(m*3)) ∧
      ∀j<P.gates.length,rep F U (A j+B j) (s+P.gates.length*M) := by
  let D:=s+P.gates.length*M
  have go (j : ℕ) (bound : j≤P.gates.length) : ∃U,More T U D (j*(m*3)) ∧ ∀i<j,rep F U (A i+B i) (s+j*M) := by
    induction j with
    | zero => exact ⟨T,by simpa using More.refl T D,by simp⟩
    | succ j ih =>
      have hj : j<P.gates.length:=bound
      obtain ⟨U,e,old⟩:=ih (by omega)
      let ix : Fin P.gates.length:=⟨j,hj⟩
      have l:=recA ix; have r:=recB ix; change A j=applyGate a A P.gates[j] at l; change B j=applyGate b B P.gates[j] at r
      have top:=P.referencesEarlier j hj; rw [List.getElem?_eq_getElem hj] at top
      have stepbound : s+(j+1)*M≤D := Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) s
      have prev : s+j*M≤s+(j+1)*M := by rw [Nat.succ_mul]; omega
      have step : ∃V,More U V D (m*3) ∧ rep F V (A j+B j) (s+(j+1)*M) := by
        rw [l,r]; cases hg : P.gates[j] with
        | input i => exact ⟨U,(More.refl _ _).widen (by omega),rep_push (start i) e (by omega)⟩
        | zero | one => simp only [applyGate,CharTwo.add_self_eq_zero]; exact ⟨U,(More.refl _ _).widen (by omega),rep_zero (e.keep z)⟩
        | add x y =>
          rw [hg] at top; obtain ⟨V,v,vr⟩:=rep_add (old x top.1) (old y top.2) (prev.trans stepbound)
          change ∃V,More U V D (m*3) ∧ rep F V ((A x+A y)+(B x+B y)) _
          have heq : A x + B x + (A y + B y)=(A x+A y)+(B x+B y) := by ac_rfl
          rw [heq] at vr; exact ⟨V,v.widen (by omega),rep_push vr (More.refl V D) prev⟩
        | mul x y =>
          rw [hg] at top; obtain ⟨ax,_,dx,_⟩:=wires x (lt_trans top.1 hj); obtain ⟨_,by',_,dy⟩:=wires y (lt_trans top.2 hj)
          have cap : M+(s+j*M)≤D := by rw [Nat.succ_mul] at stepbound; omega
          obtain ⟨V,v,vr⟩:=rep_mix (e.keep ax) (e.keep by') dx dy (old y top.2) (old x top.1) cap
          have e' : A x*(A y+B y)+B y*(A x+B x)=(A x*A y)+(B x*B y) := calc
            _ = (A x*A y+B x*B y)+(A x*B y+A x*B y) := by ring
            _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
          rw [e'] at vr; refine ⟨V,v,?_⟩; apply rep_push vr (More.refl V D); rw [Nat.succ_mul]; omega
      obtain ⟨V,v,rp⟩:=step
      refine ⟨V,by simpa only [Nat.succ_mul] using e.thenDo v,?_⟩; intro i hi
      by_cases h : i=j; simpa [h] using rp; exact rep_push (old _ (by omega)) v prev
  exact go P.gates.length le_rfl

end BooleanCorrectionIPSUniform.Difference

-- Source module: WireBooleanDefects
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire

/-- The concrete coefficient gates for every wire's Boolean axiom coexist in one
    shared circuit. Bounds do not involve unfolded leaf counts. -/
theorem wire_defects {n : ℕ} (P : DAG (Fin n)) (d : ℕ) (deg : Small P d) :
    ∃U : DAG (Fin n),U.gates.length≤P.gates.length+2+P.gates.length+P.gates.length*(n*3) ∧
      (∀p,Has P p→Has U p) ∧ Has U 0 ∧ Has U 1 ∧
      ∀j<P.gates.length,rep (boolAxiom (n:=n)) U ((dagPoly P j)^2+dagPoly P j) (P.gates.length*(2*d)) := by
  classical
  let a (i : Fin n):=(X i : Poly (Fin n))^2
  let b (i : Fin n):=(X i : Poly (Fin n))
  let A (j : ℕ):=(dagPoly P j)^2
  let B:=dagPoly P
  have Aeq (j : Fin P.gates.length) : A j.val=applyGate a A P.gates[j.val] := by
    change (dagPoly P j.val)^2=_; have h:=rule P b j; change dagPoly P j.val=applyGate b B P.gates[j.val] at h
    rw [h]; cases P.gates[j.val] <;> simp [applyGate,a,b,B,A,add_sq,CharTwo.two_eq_zero,mul_pow]
  have Beq (j : Fin P.gates.length) : B j.val=applyGate b B P.gates[j.val] := rule _ _ _
  obtain ⟨T,e0,zT⟩:=safe_emit P .zero trivial (d:=2*d) (by simp [gateValue]); change Has T 0 at zT
  obtain ⟨V,e1,one⟩:=safe_emit T .one trivial (d:=2*d) (by simp [gateValue]); change Has V 1 at one
  have pre:=e0.thenDo e1
  have sqdeg (j : ℕ) (hj : j<P.gates.length) : (A j).totalDegree≤2*d := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (deg j hj))
  obtain ⟨S,build,sq⟩:=vector V (2*d) 1 (fun j : Fin P.gates.length=>A j.val) (by
    intro j W keep; have hw : Has W (dagPoly P j.val):=keep _ (pre.keep ⟨_,j.isLt,rfl⟩)
    simpa only [A,pow_two] using (put_mul hw hw (by simpa only [A,pow_two] using sqdeg _ j.isLt)))
  have keep:=pre.thenDo build
  have zero:=build.keep (e1.keep zT); have uno:=build.keep one
  have seed (i : Fin n) : rep (boolAxiom (n:=n)) S (a i+b i) 0 := by
    refine ⟨fun j=>if j=i then 1 else 0,?_,?_⟩
    · simp [a,b,pow_two,boolAxiom,mul_ite]
    · intro j; by_cases eq : j=i <;> simp [eq,zero,uno]
  obtain ⟨U,end',all⟩:=sweep P S boolAxiom a b A B 0 (2*d) Aeq Beq (by
    intro j hj; exact ⟨sq ⟨j,hj⟩,keep.keep ⟨_,hj,rfl⟩,sqdeg _ hj,(deg _ hj).trans (by omega)⟩) seed zero
  refine ⟨U,?_,fun p h=>end'.keep (keep.keep h),end'.keep zero,end'.keep uno,?_⟩
  · have l:=keep.cost; have r:=end'.cost; simp only [Nat.mul_one] at l; omega
  · simpa only [Nat.zero_add,A,B] using all

end BooleanCorrectionIPSUniform.Difference

-- Source module: ShadowTable
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire

def shadowBudget (n g : ℕ):=g+2+g+g*(n*3)+n+(n+g)*2

theorem shadow_degree {n : ℕ} (P : DAG (Fin n)) {d : ℕ} (small : Small P d) (i : Fin (n+P.gates.length)) : (shadow P i).totalDegree≤d+1 := by
  refine Fin.addCases (fun i=>?_) (fun j=>?_) i
  · simp [shadow]
  · simpa [shadow] using (small _ j.isLt).trans (Nat.le_succ d)

theorem gen_rep {β : Type*} {n b : ℕ} (f : Fin n→Poly β) (T : DAG β) (z : Has T 0) (u : Has T 1) (i : Fin n) : rep f T (f i) b := by
  classical
  exact ⟨fun j=>if j=i then 1 else 0,by simp [mul_ite],by intro j; by_cases eq:j=i <;> simp [eq,z,u]⟩

theorem lift_rep {β : Type*} {n b : ℕ} {f : Fin n→Poly β} {v : Poly β} {T : DAG β} (h : rep f T v b) (p : Poly β) (zero : Has T 0) : rep (Fin.cons p f) T v b := by
  obtain ⟨u,h,all⟩:=h; refine ⟨Fin.cons 0 u,?_,?_⟩
  · simpa [Fin.sum_univ_succ] using h
  · intro i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [zero,all]

theorem shadow_table {n : ℕ} (P : DAG (Fin n)) (d : ℕ) (small : Small P d) :
    ∃T : DAG (Fin n),T.gates.length≤shadowBudget n P.gates.length ∧ Has T 0 ∧ Has T 1 ∧
      ∀i : Fin (n+P.gates.length),Has T (shadow P i) ∧ Has T ((shadow P i)^2+shadow P i) ∧
        rep (boolAxiom (n:=n)) T ((shadow P i)^2+shadow P i) (P.gates.length*(2*d)) := by
  obtain ⟨U,h,keep,z,one,defects⟩:=wire_defects P d small
  let cap:=2*(d+1)
  obtain ⟨V,e,vars⟩:=vector U cap 1 (fun i : Fin n=>(X i : Poly (Fin n))) (fun i W _=>safe_emit W (.input i) trivial (by simp [gateValue,cap]; omega))
  have avail (i : Fin (n+P.gates.length)) : Has V (shadow P i) := by
    refine Fin.addCases (fun i=>?_) (fun j=>?_) i; simpa [shadow] using vars i; simpa [shadow] using e.keep (keep _ ⟨j.val,j.isLt,rfl⟩)
  have rep' (i : Fin (n+P.gates.length)) : rep (boolAxiom (n:=n)) V ((shadow P i)^2+shadow P i) (P.gates.length*(2*d)) := by
    refine Fin.addCases (fun i=>?_) (fun j=>?_) i
    · simpa [shadow,pow_two,boolAxiom] using (gen_rep (b:=P.gates.length*(2*d)) boolAxiom V (e.keep z) (e.keep one) i)
    · simpa [shadow] using rep_push (defects _ j.isLt) e le_rfl
  have sq (i) : ((shadow P i)^2).totalDegree≤cap := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (shadow_degree P small i))
  obtain ⟨T,l,all⟩:=vector V cap 2 (fun i=>(shadow P i)^2+shadow P i) (by
    intro i W kw; have hx:=kw _ (avail i); obtain ⟨R,a,hs⟩:=put_mul hx hx (by simpa only [pow_two] using sq i)
    have dl := shadow_degree P small i
    have hh : ((shadow P i)^2+shadow P i).totalDegree≤cap := (totalDegree_add _ _).trans (max_le (sq i) (dl.trans (by dsimp [cap]; omega)))
    obtain ⟨S,b,hv⟩:=put_add hs (a.keep hx) (by simpa only [pow_two] using hh); exact ⟨S,a.thenDo b,by simpa only [pow_two] using hv⟩)
  refine ⟨T,?_,l.keep (e.keep z),l.keep (e.keep one),fun i=>⟨l.keep (avail i),all i,rep_push (rep' i) l le_rfl⟩⟩
  unfold shadowBudget; have a:=e.cost; have b:=l.cost; simp only [Nat.mul_one] at a; omega

end BooleanCorrectionIPSUniform.Difference

-- Source module: PullbackInputs
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire
variable {n : ℕ}

abbrev PVar (P : DAG (Fin n)) (o : Fin P.gates.length) := IPSVar (n+P.gates.length) (tseitin P o).length

def lo (P : DAG (Fin n)) (o : Fin P.gates.length) (i : PVar P o) : Poly (Fin n) := aeval (shadow P) (ipsZeroSubstitution i)
def hi (P : DAG (Fin n)) (o : Fin P.gates.length) (i : PVar P o) : Poly (Fin n) := aeval (shadow P) (ipsGeneratorSubstitution (tseitin P o) i)
def extra (p : Poly (Fin n)) : Fin (n+1)→Poly (Fin n) := Fin.cons (1+p) (boolAxiom (n:=n))
def seedDeg (g d : ℕ) := g*(2*d)+4*(d+1)

theorem input_degrees (P : DAG (Fin n)) (o : Fin P.gates.length) (d : ℕ) (sm : Small P d) (i : PVar P o) :
    (lo P o i).totalDegree≤3*(d+1) ∧ (hi P o i).totalDegree≤3*(d+1) := by
  have hx:=shadow_degree P sm
  rcases i with v|j|v
  · simp [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution]; exact (hx v).trans (by omega)
  · let C:=(tseitin P o).get j; have w:=width P o C (List.get_mem ..)
    have h:=(clause_deg (shadow P) _ hx C).trans (Nat.mul_le_mul_right _ w)
    simpa [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution,cnfPolynomial,aeval_clause,C] using h
  · let p:=shadow P v
    have dp : p.totalDegree≤d+1 := hx v
    have h : (p*p+p).totalDegree≤3*(d+1) := (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega)) (by omega))
    simpa [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution,boolAxiom,p] using h

theorem prepare_inputs (P : DAG (Fin n)) (o : Fin P.gates.length) (d : ℕ) (sm : Small P d) :
    ∃T : DAG (Fin n),T.gates.length≤shadowBudget n P.gates.length+(tseitin P o).length*(24+7*(n+1)) ∧ Has T 0 ∧ Has T (dagPoly P o.val) ∧
      rep boolAxiom T ((dagPoly P o.val)^2+dagPoly P o.val) (P.gates.length*(2*d)) ∧
      ∀v : PVar P o,Has T (lo P o v) ∧ Has T (hi P o v) ∧ rep (extra (dagPoly P o.val)) T (lo P o v+hi P o v) (seedDeg P.gates.length d) := by
  obtain ⟨S,size,z,one,tab⟩:=shadow_table P d sm
  let p:=dagPoly P o.val; let F:=extra p; let b:=P.gates.length*(2*d); let h:=d+1; let cap:=seedDeg P.gates.length d
  have hx:=shadow_degree P sm
  have out : shadow P (Fin.natAdd n o)=p := Fin.addCases_right o
  have po:=tab (Fin.natAdd n o); rw [out] at po
  let val (j : Fin (tseitin P o).length):=valClause (shadow P) ((tseitin P o).get j)
  have caps : b+4*h=cap := rfl
  obtain ⟨U,e,cl⟩:=bulk S cap (tseitin P o).length (24+7*(n+1)) (fun T j=>Has T (val j) ∧ rep F T (val j) cap)
    (fun z _ info=>⟨z.keep info.1,rep_push info.2 z le_rfl⟩) (by
      intro j T k e; let C:=(tseitin P o).get j
      rcases (origin P o C).mp (List.get_mem ..) with head|⟨g,r,bad,eq⟩
      · have ve : val j=1+p := by change valClause _ C=_; rw [head]; simp [valClause,force,valLit,out]
        have dp : p.totalDegree≤h := (sm _ o.isLt).trans (Nat.le_succ d)
        obtain ⟨V,v,hp⟩:=put_add (e.keep one) (e.keep po.1) (d:=cap) ((totalDegree_add _ _).trans (max_le (by simp) (dp.trans (by omega))))
        refine ⟨V,v.widen (by omega),ve ▸ hp,?_⟩; rw [ve]; exact gen_rep F V (v.keep (e.keep z)) (v.keep (e.keep one)) (0 : Fin (n+1))
      · have ve : val j=valClause (shadow P) (rowClause (slots g P.gates[g.val]) r) := congrArg (valClause (shadow P)) eq
        obtain ⟨V,q,ready,coeff⟩:=build_gate_row P.gates[g.val] (slots g P.gates[g.val]) r (shadow P) F T h b cap (shadow_rule P g) bad
          (fun i=>e.keep (tab i).1) hx (e.keep one) (e.keep z)
          (fun i=>lift_rep (rep_push (tab i).2.2 e le_rfl) (1+p) (e.keep z)) caps.le
        exact ⟨V,q,ve ▸ ready,ve ▸ coeff⟩)
  refine ⟨U,by have :=e.cost; omega,e.keep z,e.keep po.1,rep_push po.2.2 e le_rfl,?_⟩
  intro v; rcases v with i|j|i
  · have rz : rep F U 0 cap := rep_zero (e.keep z)
    simp only [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution,aeval_X,CharTwo.add_self_eq_zero]; exact ⟨e.keep (tab i).1,e.keep (tab i).1,rz⟩
  · simp only [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution,map_zero,cnfPolynomial,aeval_clause,zero_add]; exact ⟨e.keep z,(cl j).1,(cl j).2⟩
  · have rb:=lift_rep (rep_push (tab i).2.2 e (show b≤cap by omega)) (1+p) (e.keep z)
    simp only [lo,hi,ipsZeroSubstitution,ipsGeneratorSubstitution,map_zero,boolAxiom,map_add,map_mul,map_pow,aeval_X,zero_add,←pow_two]
    exact ⟨e.keep z,e.keep (tab i).2.1,rb⟩

end BooleanCorrectionIPSUniform.Difference

-- Source module: SubstituteAllWires
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire

/-- Substitution by degree-bounded polynomials multiplies semantic total degree
by at most the degree bound. -/
theorem totalDegree_aeval_le_mul
    {ι κ : Type*} [Fintype ι]
    (f : ι → MvPolynomial κ F2) (M : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ M) (P : MvPolynomial ι F2) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree * M := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  calc
    ((algebraMap F2 (MvPolynomial κ F2)) (P.coeff e) *
        ∏ i : ι, f i ^ e i).totalDegree ≤
        ((algebraMap F2 (MvPolynomial κ F2)) (P.coeff e)).totalDegree +
          (∏ i : ι, f i ^ e i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i : ι, e i * M := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
      calc
        (∏ i : ι, f i ^ e i).totalDegree ≤
            ∑ i : ι, (f i ^ e i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i : ι, e i * M := by
          apply Finset.sum_le_sum
          intro i _
          exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i : ι, e i) * M := by rw [Finset.sum_mul]
    _ = e.sum (fun _ a => a) * M := by
      rw [Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)]
    _ ≤ P.totalDegree * M := Nat.mul_le_mul_right M (MvPolynomial.le_totalDegree he)

variable {α β : Type*} {m : ℕ}

def substitutedValue (P : DAG α) (a : α → Poly β) (j : ℕ) : Poly β :=
  MvPolynomial.aeval a (dagPoly P j)

theorem eval_rule (P : DAG α) (a : α → Poly β) (j : Fin P.gates.length) :
    substitutedValue P a j.val = applyGate a (substitutedValue P a) P.gates[j.val] := by
  have h := rule P (fun i => (X i : Poly α)) j
  have heq : aeval a (dagPoly P j.val) =
      aeval a (applyGate (fun i => (X i : Poly α)) (dagOutput P (fun i => (X i : Poly α))) P.gates[j.val]) := by
    change aeval a (dagOutput P (fun i => (X i : Poly α)) j.val) = _
    rw [h]
  rw [show substitutedValue P a j.val = aeval a (dagPoly P j.val) by rfl, heq]
  cases hg : P.gates[j.val] <;> simp [applyGate, aeval_def, dagPoly, dagOutput, substitutedValue, hg]

theorem substitute_wires (P : DAG α) [Fintype α] [Fintype β]
    (T : DAG β) (d L : ℕ) (small : Small P d)
    (a : α → Poly β) (a_degree : ∀ i, (a i).totalDegree ≤ L)
    (a_has : ∀ i, Has T (a i)) :
    ∃ U, More T U (d * L) P.gates.length ∧
      ∀ j < P.gates.length, Has U (substitutedValue P a j) := by
  classical
  let value := substitutedValue P a
  have degree (j : ℕ) (hj : j < P.gates.length) : (value j).totalDegree ≤ d * L := by
    unfold value substitutedValue
    exact (totalDegree_aeval_le_mul a L a_degree (dagPoly P j)).trans
      (Nat.mul_le_mul_right L (small j hj))
  have go (j : ℕ) (bound : j ≤ P.gates.length) :
      ∃ U, More T U (d * L) j ∧ ∀ i < j, Has U (value i) := by
    induction j with
    | zero => exact ⟨T, by simpa using More.refl T (d * L), by simp⟩
    | succ j ih =>
        have hj : j < P.gates.length := by omega
        obtain ⟨U, e, old⟩ := ih (by omega)
        let ix : Fin P.gates.length := ⟨j, hj⟩
        have ruleHere := eval_rule P a ix
        change value j = applyGate a value P.gates[j] at ruleHere
        have top := P.referencesEarlier j hj
        rw [List.getElem?_eq_getElem hj] at top
        have step : ∃ V, More U V (d * L) 1 ∧ Has V (value j) := by
          rw [ruleHere]
          cases hg : P.gates[j] with
          | input i =>
              exact ⟨U, (More.refl U (d * L)).widen (by omega), e.keep (a_has i)⟩
          | zero => exact safe_emit U .zero trivial (by simp [gateValue])
          | one => exact safe_emit U .one trivial (by simp [gateValue])
          | add x y =>
              rw [hg] at top
              have dx := degree j hj; rw [ruleHere,hg] at dx
              exact put_add (old x top.1) (old y top.2) dx
          | mul x y =>
              rw [hg] at top
              have dx := degree j hj; rw [ruleHere,hg] at dx
              exact put_mul (old x top.1) (old y top.2) dx
        obtain ⟨V, z, here⟩ := step
        refine ⟨V, ?_, ?_⟩
        · simpa [Nat.succ_eq_add_one] using e.thenDo z
        · intro i hi
          by_cases heq : i = j
          · simpa [heq] using here
          · exact z.keep (old i (by omega))
  obtain ⟨U, e, all⟩ := go P.gates.length le_rfl
  refine ⟨U, ?_, ?_⟩
  · simpa using e
  · simpa only [value] using all


end BooleanCorrectionIPSUniform.Difference

-- Source module: EliminateUnitGenerator
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr

/-- Eliminate the unit contribution in the first generator using its Boolean
relation, constructing one actual circuit output for every variable. -/
theorem eliminate_output_unit {n : ℕ} (p : Poly (Fin n)) (T : DAG (Fin n))
    (a b d : ℕ) (hp : Has T p) (hz : Has T 0)
    (hunit : rep (Fin.cons (1 + p) (boolAxiom (n := n))) T 1 b)
    (hbool : rep (boolAxiom (n := n)) T (p ^ 2 + p) a)
    (hdeg : p.totalDegree ≤ d) :
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      p = ∑ i : Fin n,
        boolAxiom i * (dagOutputsPoly Q).getD i.val 0 ∧
      (∀ i : Fin n,
        ((dagOutputsPoly Q).getD i.val 0).totalDegree ≤ max (a+b) (d+b)) ∧
      Q.gates.length ≤ T.gates.length + 3*n := by
  classical
  obtain ⟨u,hu,up⟩:=hunit; obtain ⟨v,hv,vp⟩:=hbool
  rw [Fin.sum_univ_succ] at hu; simp only [Fin.cons_zero,Fin.cons_succ] at hu
  let c (i : Fin n):=u 0*v i+p*u i.succ
  let cap:=max (a+b) (d+b)
  have left (i : Fin n) : (u 0*v i).totalDegree≤cap := by
    have h:=(totalDegree_mul (u 0) (v i)).trans (Nat.add_le_add (up 0).2 (vp i).2); dsimp [cap]; omega
  have right (i : Fin n) : (p*u i.succ).totalDegree≤cap := (totalDegree_mul _ _).trans ((Nat.add_le_add hdeg (up i.succ).2).trans (Nat.le_max_right ..))
  have deg (i : Fin n) : (c i).totalDegree≤cap := (totalDegree_add _ _).trans (max_le (left i) (right i))
  obtain ⟨U,e,av⟩:=vector T cap 3 c (by
    intro i V keep; obtain ⟨L,l,hl⟩:=put_mul (keep _ (up 0).1) (keep _ (vp i).1) (left i)
    obtain ⟨R,r,hr⟩:=put_mul (l.keep (keep _ hp)) (l.keep (keep _ (up i.succ).1)) (right i)
    obtain ⟨W,w,hw⟩:=put_add (r.keep hl) hr (deg i); exact ⟨W,(l.thenDo r).thenDo w,hw⟩)
  let ix (i : Fin n):=Classical.choose (av i)
  have spec (i : Fin n) : ix i<U.gates.length ∧ dagPoly U (ix i)=c i := Classical.choose_spec (av i)
  let Q : DAG (Fin n):={U with outputs:=List.ofFn ix,outputsValid:=by intro k hk; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hk; exact (spec i).1}
  have get (i : Fin n) : (dagOutputsPoly Q).getD i.val 0=c i := by
    change ((List.ofFn ix).map (dagPoly U)).getD i.val 0=c i
    rw [List.map_ofFn]; simpa [List.getD,List.getElem?_ofFn,i.isLt] using (spec i).2
  refine ⟨Q,by simp [Q],?_,fun i=>get i ▸ deg i,by have l:=e.cost; change U.gates.length≤_; omega⟩
  simp_rw [get]; calc
    p = p*1 := by rw [mul_one]
    _ = p*((1+p)*u 0+∑i : Fin n,boolAxiom i*u i.succ) := congrArg (p*·) hu
    _ = u 0*(p^2+p)+p*(∑i : Fin n,boolAxiom i*u i.succ) := by ring
    _ = ∑i : Fin n,boolAxiom i*c i := by rw [hv,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; dsimp [c]; ring

end BooleanCorrectionIPSUniform.Difference

-- Source module: ExtractCorrection
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Difference
open HomLift Construction.Expr Wire

private theorem composed {α β γ : Type*} (a : α→Poly β) (b : β→Poly γ) (p : Poly α) :
    aeval (fun v=>aeval b (a v)) p=aeval b (aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq=>simp [hp,hq]
  | mul_X p i hp=>simp [hp]

def gateBudget (n g len j : ℕ):=shadowBudget n g+len*(24+7*(n+1))+j+j+j*((n+1)*3)+3*n

def coeffBudget (g d j cd : ℕ):=seedDeg g d+j*(cd*(3*(d+1)))

theorem extract {n : ℕ} (P : DAG (Fin n)) (o : Fin P.gates.length) (d : ℕ) (sm : Small P d)
    (C : DAG (PVar P o)) (t cd : ℕ) (cs : Small C cd) (cert : circuitIPSCertificate (tseitin P o) C t) :
    ∃Q : DAG (Fin n),Q.outputs.length=n ∧ CorrectionIdentity P o.val Q ∧
      (∀i : Fin n,((dagOutputsPoly Q).getD i.val 0).totalDegree≤max (P.gates.length*(2*d)) d+coeffBudget P.gates.length d C.gates.length cd) ∧
      Q.gates.length≤gateBudget n P.gates.length (tseitin P o).length C.gates.length := by
  obtain ⟨T,size,z,p,pb,init⟩:=prepare_inputs P o d sm
  let L:=3*(d+1); let M:=cd*L; let s:=seedDeg P.gates.length d
  have ds:=input_degrees P o d sm
  obtain ⟨A,e,low⟩:=substitute_wires C T cd L cs (lo P o) (fun i=>(ds i).1) (fun i=>(init i).1)
  obtain ⟨B,f,high⟩:=substitute_wires C A cd L cs (hi P o) (fun i=>(ds i).2) (fun i=>e.keep (init i).2.1)
  let keep:=e.thenDo f
  have degree (q : PVar P o→Poly (Fin n)) (dq : ∀i,(q i).totalDegree≤L) (j : ℕ) (hj : j<C.gates.length) : (substitutedValue C q j).totalDegree≤M :=
    (totalDegree_aeval_le_mul q L dq _).trans (Nat.mul_le_mul_right _ (cs _ hj))
  obtain ⟨W,w,all⟩:=sweep C B (extra (dagPoly P o.val)) (lo P o) (hi P o) (substitutedValue C (lo P o)) (substitutedValue C (hi P o)) s M
    (eval_rule C (lo P o)) (eval_rule C (hi P o)) (fun j hj=>⟨f.keep (low j hj),high j hj,degree _ (fun i=>(ds i).1) _ hj,degree _ (fun i=>(ds i).2) _ hj⟩)
    (fun i=>rep_push (init i).2.2 keep le_rfl) (keep.keep z)
  have last:=all t (C.outputsValid _ cert.1)
  have l : substitutedValue C (lo P o) t=0 := (composed _ _ _).trans (by rw [cert.2.1,map_zero])
  have r : substitutedValue C (hi P o) t=1 := (composed _ _ _).trans (by rw [cert.2.2,map_one])
  rw [l,r,zero_add] at last
  obtain ⟨Q,ql,eq,ds',g⟩:=eliminate_output_unit (dagPoly P o.val) W (P.gates.length*(2*d)) (s+C.gates.length*M) d
    (w.keep (keep.keep p)) (w.keep (keep.keep z)) last (rep_push (rep_push pb keep le_rfl) w le_rfl) (sm _ o.isLt)
  refine ⟨Q,ql,eq,fun i=>(ds' i).trans ?_,?_⟩
  · change max (_+_) (_+_)≤max _ _+(s+C.gates.length*M); omega
  · unfold gateBudget; have e':=e.cost; have f':=f.cost; have w':=w.cost; omega

end BooleanCorrectionIPSUniform.Difference

-- Source module: HomLiftCircuit
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.HomLift
open Construction.Expr
variable {ι : Type*}
private abbrev part (j : ℕ) (p : Poly ι) : Poly ι:=homogeneousComponent j p
private theorem part_le (p : Poly ι) (j : ℕ) : (part j p).totalDegree≤j := (homogeneousComponent_isHomogeneous j p).totalDegree_le

private structure Ready (T : DAG ι) (vs : List (Poly ι)) (d : ℕ) : Prop where
  zero : Has T 0
  parts : ∀p∈vs,∀j≤d,Has T (part j p)
private theorem Ready.get {T : DAG ι} {vs : List (Poly ι)} {d : ℕ} (h : Ready T vs d) (i j : ℕ) (hj : j≤d) : Has T (part j (vs.getD i 0)) := by
  by_cases hi : i<vs.length
  · have hr:=h.parts vs[i] (List.getElem_mem hi) j hj; simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hr
  · have hi' : vs.length ≤ i := by omega
    simpa [List.getD,List.getElem?_eq_none hi',part] using h.zero

private theorem make_component (T : DAG ι) (vs : List (Poly ι)) (d : ℕ) (ready : Ready T vs d) (g : Gate ι) (j : ℕ) (hj : j≤d) :
    Built T d (2*d+3) (part j (gateValue (fun i=>X i) vs g)) := by
  cases g with
  | zero => rw [show gateValue _ vs (.zero : Gate ι)=0 from rfl,show part j (0 : Poly ι)=0 from component_zero j]; exact (existing ready.zero d).widen (by omega)
  | one =>
    change Built T d _ (homogeneousComponent j (1 : Poly ι)); rw [component_one]; split
    · exact (safe_emit T .one trivial (by simp [gateValue])).widen (by omega)
    · exact (existing ready.zero d).widen (by omega)
  | input i =>
    change Built T d _ (homogeneousComponent j (X i : Poly ι)); rw [component_input]; split
    · next h => exact (safe_emit T (.input i) trivial (by simp [gateValue]; omega)).widen (by omega)
    · exact (existing ready.zero d).widen (by omega)
  | add a b =>
    change Built T d _ (homogeneousComponent j (vs.getD a 0+vs.getD b 0)); rw [component_add]
    apply Built.widen (put_add (ready.get a j hj) (ready.get b j hj) ((totalDegree_add _ _).trans (max_le ((part_le _ _).trans hj) ((part_le _ _).trans hj)))) (by omega)
  | mul a b =>
    change Built T d _ (homogeneousComponent j (vs.getD a 0*vs.getD b 0)); rw [component_mul]
    have deg (k : ℕ) (hk : k<j+1) : ((part k (vs.getD a 0))*(part (j-k) (vs.getD b 0))).totalDegree≤d := by
      apply (totalDegree_mul _ _).trans; have A:=part_le (vs.getD a 0) k; have B:=part_le (vs.getD b 0) (j-k); omega
    apply (sumFrom T d (j+1) 1 (fun k=>part k (vs.getD a 0)*part (j-k) (vs.getD b 0)) deg ?_).widen (by omega)
    intro k hk U keep; exact put_mul (keep _ (ready.get a k (by omega))) (keep _ (ready.get b (j-k) (by omega))) (deg k hk)

private theorem walk (d : ℕ) (gs : List (Gate ι)) (T : DAG ι) (vs : List (Poly ι)) (r : Ready T vs d) :
    ∃U,More T U d (gs.length*((d+1)*(2*d+3))) ∧ Ready U (gs.foldl (fun s g=>s++[gateValue (fun i=>X i) s g]) vs) d := by
  induction gs generalizing T vs with
  | nil => exact ⟨T,by simpa using More.refl T d,r⟩
  | cons g gs ih =>
    obtain ⟨U,step,added⟩:=batch T d (d+1) (2*d+3) (fun j=>part j (gateValue (fun i=>X i) vs g)) (by
      intro j hj V keep; exact make_component V vs d ⟨keep _ r.zero,fun p hp k hk=>keep _ (r.parts p hp k hk)⟩ g j (by omega))
    have r' : Ready U (vs++[gateValue (fun i=>X i) vs g]) d := by
      refine ⟨step.keep r.zero,?_⟩; intro p hp j hj; simp only [List.mem_append,List.mem_singleton] at hp
      rcases hp with old|rfl; exact step.keep (r.parts _ old _ hj); exact added _ (by omega)
    obtain ⟨R,steps,res⟩:=ih U _ r'
    refine ⟨R,?_,res⟩; simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using step.thenDo steps

/-- Even when the original circuit has arbitrarily high degree intermediate gates,
    the replacement has every gate of degree ≤d and a polynomial number of gates. -/
theorem bounded_circuit (P : DAG ι) (o d : ℕ) (hp : (dagPoly P o).totalDegree≤d) :
    ∃Q : DAG ι,∃u∈Q.outputs,Q.outputs=[u] ∧ dagPoly Q u=dagPoly P o ∧ Small Q d ∧
      Q.gates.length≤1+P.gates.length*((d+1)*(2*d+3))+(d+2) := by
  let E : DAG ι:=⟨[],[],by simp,by simp⟩
  have emp : Small E d := by intro i hi; simp [E] at hi
  obtain ⟨T,entry,z⟩:=safe_emit E .zero trivial (d:=d) (by simp [gateValue]); change Has T 0 at z
  obtain ⟨U,m,r⟩:=walk d P.gates T [] ⟨z,by simp⟩
  have parts (j : ℕ) (hj : j≤d) : Has U (part j (dagPoly P o)) := r.get o j hj
  obtain ⟨V,s,u,hu,v⟩:=sumFrom U d (d+1) 0 (fun j=>part j (dagPoly P o)) (fun j hj=>(part_le _ _).trans (by omega)) (fun j hj W keep=>existing (keep _ (parts j (by omega))) d)
  let Q : DAG ι := {V with outputs:=[u],outputsValid:=by simpa using hu}
  refine ⟨Q,u,by simp [Q],rfl,v.trans (recover _ hp),s.small (m.small (entry.small emp)),?_⟩
  change V.gates.length≤_; have a:=entry.cost; have b:=m.cost; have c:=s.cost
  change T.gates.length≤0+1 at a; simp only [Nat.zero_add,Nat.mul_one] at c; omega

end BooleanCorrectionIPSUniform.HomLift

-- Source module: UniformEquivalence
noncomputable section
open MvPolynomial
namespace BooleanCorrectionIPSUniform.Construction
open HomLift Wire Difference
local instance boundNumeral (n : ℕ) : OfNat Bound n := ⟨Bound.num n⟩
local instance : Add Bound := ⟨Bound.plus⟩
local instance : Mul Bound := ⟨Bound.times⟩
local instance : Pow Bound ℕ := ⟨Bound.power⟩
private def homogeneousBudget (g d : Bound) : Bound := 1+g*((d+1)*(2*d+3))+(d+2)

theorem ips_implies_correction : UniformCNFIPS→UniformBooleanCorrectionExact := by
  rintro ⟨k,c,ips⟩
  let x:=Bound.X; let g:=homogeneousBudget x x
  let m:Bound:=1+8*g; let w:=x+g; let a:Bound:=w+m+m*(1+3*(w+2))+w+1
  let ce:Bound:=a^k*Bound.num c; let j:=homogeneousBudget ce ce
  let sh:Bound:=g+2+g+g*(x*3)+x+(x+g)*2
  let nodes:Bound:=sh+m*(24+7*(x+1))+j+j+j*((x+1)*3)+3*x
  let seed:Bound:=g*(2*x)+4*(x+1)
  let coeff:Bound:=g*(2*x)+x+(seed+j*(ce*(3*(x+1))))
  let bits:Bound:=(x+2*nodes+x+3)^(2:ℕ); let cap:=coeff+bits
  refine ⟨cap.k,cap.c,?_⟩; intro n P o _ zero
  let d:=(dagPoly P o).totalDegree; let B:=n+dagEncodingBits P Fin.val+d+1
  have Bpos : 1≤B := by dsimp [B]; omega
  have nle : n≤B := by dsimp [B]; omega
  have dle : d≤B := by dsimp [B]; omega
  have Ple : P.gates.length≤B := (gates_le_bits P Fin.val).trans (by dsimp [B]; omega)
  obtain ⟨R,u,hu,_,same,small,gl⟩:=bounded_circuit P o d le_rfl
  let i : Fin R.gates.length:=⟨u,R.outputsValid u hu⟩
  have gr : R.gates.length≤g.f B := by apply gl.trans; change _≤1+B*((B+1)*(2*B+3))+(B+2); gcongr
  let φ:=tseitin R i
  have len : φ.length≤m.f B := (length_bound R i).trans (show 1+8*R.gates.length≤1+8*g.f B by omega)
  have N : n+R.gates.length≤w.f B := Nat.add_le_add nle gr
  have scale : cnfEncodingBits φ+(n+R.gates.length)+1≤a.f B := by
    have bound:=encoding_size R i
    change cnfEncodingBits φ≤(n+R.gates.length)+(1+8*R.gates.length)+(1+8*R.gates.length)*(1+3*((n+R.gates.length)+2)) at bound
    have row : 1+8*R.gates.length≤m.f B := by change _≤1+8*g.f B; omega
    have h : cnfEncodingBits φ≤w.f B+m.f B+m.f B*(1+3*(w.f B+2)) := by apply bound.trans; gcongr
    change _≤w.f B+m.f B+m.f B*(1+3*(w.f B+2))+w.f B+1; omega
  have certBound : (cnfEncodingBits φ+(n+R.gates.length)+1)^k*c≤ce.f B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale k)
  have uns : CNFUnsatisfiable φ := tseitin_unsat R i (by change BooleanZero (dagPoly R u); rwa [same])
  obtain ⟨C,t,hc,cd,size⟩:=ips _ φ uns
  have cg := (gates_le_bits _ _).trans (size.trans certBound)
  obtain ⟨S,v,hv,_,ss,cs,sl⟩:=bounded_circuit C t (ce.f B) (cd.trans certBound)
  have sg : S.gates.length≤j.f B := by apply sl.trans; change _≤1+ce.f B*((ce.f B+1)*(2*ce.f B+3))+(ce.f B+2); gcongr
  have sv : circuitIPSCertificate φ S v := ⟨hv,by rw [ss]; exact hc.2.1,by rw [ss]; exact hc.2.2⟩
  obtain ⟨Q,ql,qeq,qd,qg⟩:=extract R i d small S v (ce.f B) cs sv
  have gn : Q.gates.length≤nodes.f B := by
    apply qg.trans; unfold gateBudget shadowBudget; change _≤g.f B+2+g.f B+g.f B*(B*3)+B+(B+g.f B)*2+m.f B*(24+7*(B+1))+j.f B+j.f B+j.f B*((B+1)*3)+3*B; gcongr
  have qs : dagEncodingBits Q Fin.val≤bits.f B := by apply (encoding_bound Q Fin.val n (fun i=>i.isLt.le)).trans; rw [ql]; change _≤(B+2*nodes.f B+B+3)^2; gcongr
  have cq : max (R.gates.length*(2*d)) d≤ g.f B*(2*B)+B := by
    have hh : R.gates.length*(2*d)≤g.f B*(2*B) := by gcongr
    omega
  have cq' : coeffBudget R.gates.length d S.gates.length (ce.f B)≤seed.f B+j.f B*(ce.f B*(3*(B+1))) := by
    unfold coeffBudget seedDeg; change _≤g.f B*(2*B)+4*(B+1)+j.f B*(ce.f B*(3*(B+1))); gcongr
  refine ⟨Q,ql,?_,?_,?_⟩
  · change dagPoly R u=_ at qeq; rwa [same] at qeq
  · intro i; have lim:= (qd i).trans (Nat.add_le_add cq cq'); apply lim.trans; apply le_trans _ (cap.ok B Bpos)
    change g.f B*(2*B)+B+(seed.f B+j.f B*(ce.f B*(3*(B+1))))≤coeff.f B+bits.f B; exact Nat.le_add_right _ _
  · exact qs.trans ((Nat.le_add_left (bits.f B) (coeff.f B)).trans (cap.ok B Bpos))

end BooleanCorrectionIPSUniform.Construction

theorem BooleanCorrectionIPSUniform.boolean_correction_iff_cnf_ips : BooleanCorrectionIPSUniform.BooleanCorrectionIPSUniformEquivalence :=
  ⟨BooleanCorrectionIPSUniform.Construction.ips_implies_correction,BooleanCorrectionIPSUniform.Construction.correction_implies_ips⟩

-- GeneralCoreTransfer
noncomputable section
namespace IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer
abbrev BGate := BooleanCorrectionIPSUniform.Gate
abbrev BDag := BooleanCorrectionIPSUniform.DAG

def gateTo {ι : Type*} : IPSToQuadraticTwoOccurrenceFactorCore.Gate ι→BGate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j
def gateFrom {ι : Type*} : BGate ι→IPSToQuadraticTwoOccurrenceFactorCore.Gate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j

def toBase {ι : Type*} (P : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι) : BDag ι := ⟨P.gates.map gateTo,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateTo,hg] at * <;> exact hh,by simpa using P.outputsValid⟩
def fromBase {ι : Type*} (P : BDag ι) : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι := ⟨P.gates.map gateFrom,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateFrom,hg] at * <;> exact hh,by simpa using P.outputsValid⟩

theorem poly_preserve {ι : Type*} (P : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι) (i : ℕ) : BooleanCorrectionIPSUniform.dagPoly (toBase P) i=IPSToQuadraticTwoOccurrenceFactorCore.dagPoly P i := by
  have same (g : IPSToQuadraticTwoOccurrenceFactorCore.Gate ι) (vs : List (MvPolynomial ι (ZMod 2))) : BooleanCorrectionIPSUniform.gateValue (fun j=>MvPolynomial.X j) vs (gateTo g)=IPSToQuadraticTwoOccurrenceFactorCore.gateValue (fun j=>MvPolynomial.X j) vs g := by cases g <;> rfl
  change (((P.gates.map gateTo).foldl _ []).getD i 0)=_; simp only [List.foldl_map,same]; rfl

theorem cost_preserve {ι : Type*} [Fintype ι] (P : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι) (lab : ι→ℕ) : BooleanCorrectionIPSUniform.dagEncodingBits (toBase P) lab=IPSToQuadraticTwoOccurrenceFactorCore.dagEncodingBits P lab := by
  unfold BooleanCorrectionIPSUniform.dagEncodingBits IPSToQuadraticTwoOccurrenceFactorCore.dagEncodingBits; simp only [toBase,List.length_map,List.foldl_map]
  congr 2; congr 1; funext z g; cases g <;> rfl

theorem roundB {ι : Type*} (P : BDag ι) : toBase (fromBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem roundS {ι : Type*} (P : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι) : fromBase (toBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem from_poly {ι : Type*} (P : BDag ι) (i : ℕ) : IPSToQuadraticTwoOccurrenceFactorCore.dagPoly (fromBase P) i=BooleanCorrectionIPSUniform.dagPoly P i := (poly_preserve _ _).symm.trans (by rw [roundB])
theorem from_cost {ι : Type*} [Fintype ι] (P : BDag ι) (lab : ι→ℕ) : IPSToQuadraticTwoOccurrenceFactorCore.dagEncodingBits (fromBase P) lab=BooleanCorrectionIPSUniform.dagEncodingBits P lab := (cost_preserve _ _).symm.trans (by rw [roundB])
theorem outs {ι : Type*} (P : IPSToQuadraticTwoOccurrenceFactorCore.DAG ι) : BooleanCorrectionIPSUniform.dagOutputsPoly (toBase P)=IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly P := by
  change P.outputs.map (BooleanCorrectionIPSUniform.dagPoly (toBase P))=P.outputs.map (IPSToQuadraticTwoOccurrenceFactorCore.dagPoly P); apply List.map_congr_left; intro i _; exact poly_preserve P i
theorem from_outs {ι : Type*} (P : BDag ι) : IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly (fromBase P)=BooleanCorrectionIPSUniform.dagOutputsPoly P := (outs _).symm.trans (by rw [roundB])


theorem ips_iff : IPSToQuadraticTwoOccurrenceFactorCore.UniformCNFIPS ↔ BooleanCorrectionIPSUniform.UniformCNFIPS := by
  constructor
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n φ hu; obtain ⟨T,o,mem,zero,one,deg,enc⟩:=h n φ hu
    refine ⟨toBase T,o,⟨mem,?_,?_⟩,?_,?_⟩
    · rw [poly_preserve]; exact zero
    · rw [poly_preserve]; exact one
    · rw [poly_preserve]; exact deg
    · rw [cost_preserve]; exact enc
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n φ hu; obtain ⟨T,o,cert,deg,enc⟩:=h n φ hu
    refine ⟨fromBase T,o,cert.1,?_,?_,?_,?_⟩
    · rw [from_poly]; exact cert.2.1
    · rw [from_poly]; exact cert.2.2
    · rw [from_poly]; exact deg
    · rw [from_cost]; exact enc

theorem correction_iff : IPSToQuadraticTwoOccurrenceFactorCore.GeneralBooleanCorrectionExact ↔ BooleanCorrectionIPSUniform.UniformBooleanCorrectionExact := by
  constructor
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (fromBase P) o ho (by rw [from_poly]; exact zero)
    refine ⟨toBase Q,len,?_,?_,?_⟩
    · change IPSToQuadraticTwoOccurrenceFactorCore.dagPoly (fromBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD i.val 0 at identity
      change BooleanCorrectionIPSUniform.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly (toBase Q)).getD i.val 0
      rw [outs]; rw [from_poly] at identity; exact identity
    · intro i; rw [outs]; simpa only [from_poly,from_cost] using deg i
    · rw [cost_preserve]; simpa only [from_poly,from_cost] using size
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (toBase P) o ho (by rw [poly_preserve]; exact zero)
    refine ⟨fromBase Q,len,?_,?_,?_⟩
    · change BooleanCorrectionIPSUniform.dagPoly (toBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 at identity
      change IPSToQuadraticTwoOccurrenceFactorCore.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly (fromBase Q)).getD i.val 0; rw [from_outs]; rw [poly_preserve] at identity; exact identity
    · intro i; rw [from_outs]; simpa only [poly_preserve,cost_preserve] using deg i
    · rw [from_cost]; simpa only [poly_preserve,cost_preserve] using size

theorem shared_equivalence : IPSToQuadraticTwoOccurrenceFactorCore.UniformCNFIPS ↔ IPSToQuadraticTwoOccurrenceFactorCore.GeneralBooleanCorrectionExact := ips_iff.trans (BooleanCorrectionIPSUniform.boolean_correction_iff_cnf_ips.trans correction_iff.symm)

end IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer

-- TwoOccurrenceBus
noncomputable section
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2

/-- A trunk has one more vertex than splitters. Every read has a private leaf,
    even if all three ports of one constraint read the same logical wire. -/
abbrev Port (w q : ℕ) := (Fin w × Fin (3*q+1)) ⊕ (Fin w × Fin (3*q))
abbrev Row (w q : ℕ) := (Fin w × Fin (3*q)) ⊕ Fin q

def tick {q : ℕ} (r : Fin q) (p : Fin 3) : Fin (3*q) := ⟨3*r.val+p.val,by omega⟩
theorem tick_div {q : ℕ} (r : Fin q) (p : Fin 3) : (tick r p).val/3=r.val := by simp [tick]; omega

def splitter {w q : ℕ} (j : Fin w) (k : Fin (3*q)) : Fin 3 → Port w q :=
  ![Sum.inl (j,k.castSucc),Sum.inl (j,k.succ),Sum.inr (j,k)]

def slots {w q : ℕ} (source : Fin q → Fin 3 → Fin w) : Row w q → (Fin 3 ↪ Port w q)
  | .inl (j,k) => ⟨splitter j k,by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [splitter,Fin.ext_iff] at *⟩
  | .inr r => ⟨fun i => .inr (source r i,tick r i),by
      intro a b h; have t : tick r a=tick r b := (Prod.mk.inj (Sum.inr.inj h)).2
      apply Fin.ext; have := congrArg Fin.val t; simp [tick] at this; exact this⟩

def near {w q : ℕ} : Port w q → Finset (Row w q)
  | .inl (j,k) =>
      (if h : k.val < 3*q then {Sum.inl (j,⟨k.val,h⟩)} else ∅) ∪
      (if h : 0 < k.val then {Sum.inl (j,⟨k.val-1,by omega⟩)} else ∅)
  | .inr (j,k) => {Sum.inl (j,k),Sum.inr ⟨k.val/3,by omega⟩}

theorem near_card {w q : ℕ} (v : Port w q) : (near v).card ≤ 2 := by
  rcases v with ⟨j,k⟩|⟨j,k⟩
  · simp only [near]; split <;> split <;> simp_all <;> exact Finset.card_le_two
  · simp [near]

theorem in_near {w q : ℕ} (source : Fin q → Fin 3 → Fin w) (f : Row w q) (i : Fin 3) : f∈near (slots source f i) := by
  rcases f with ⟨j,k⟩|r
  · fin_cases i
    · simp [slots,splitter,near,k.isLt]
    · simp [slots,splitter,near]
    · simp [slots,splitter,near]
  · change Sum.inr r ∈ near (Sum.inr (source r i,tick r i)); simp [near,Fin.ext_iff,tick_div]

abbrev N (w q : ℕ) := Fintype.card (Port w q)
def portCode {w q : ℕ} : Port w q ≃ Fin (N w q) := Fintype.equivFin _
def numbered {w q : ℕ} (source : Fin q → Fin 3 → Fin w) (f : Row w q) := (slots source f).trans portCode.toEmbedding

theorem port_card (w q : ℕ) : N w q=w*(3*q+1)+w*(3*q) := by simp [N,Port]
theorem row_card (w q : ℕ) : Fintype.card (Row w q)=w*(3*q)+q := by simp [Row]

def rows (w q : ℕ) : List (Row w q) := Finset.univ.toList

theorem rows_charge {w q : ℕ} {p : Row w q→Bool} (v : Port w q) (hp : ∀r, p r = true → r ∈ near v) : (rows w q).countP p ≤ 2 := by
  classical
  rw [List.countP_eq_length_filter]; change ((Finset.univ : Finset (Row w q)).toList.filter p).length≤2
  let a := (Finset.univ.toList : List (Row w q)).filter p
  have nd : a.Nodup := (Finset.nodup_toList (Finset.univ : Finset (Row w q))).filter p
  have sub : a.toFinset ⊆ near v := by
    intro r hr; have mem : r∈a := List.mem_toFinset.mp hr; exact hp r (List.mem_filter.mp mem).2
  exact (List.toFinset_card_of_nodup nd ▸ Finset.card_le_card sub).trans (near_card v)

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- FactorPatterns
noncomputable section
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2

open IPSToQuadraticTwoOccurrenceFactorCore

inductive Kind where
  | equal3 | input | zero | one | add | mul | accept
  deriving DecidableEq

def gateFormula {R : Type*} [CommSemiring R] (k : Kind) (z a b : R) : R :=
  match k with
  | .equal3 => 1 + z + a + b + z*a + z*b + a*b
  | .input => 1 + z + a
  | .zero => 1 + z
  | .one => z
  | .add => 1 + z + a + b
  | .mul => 1 + z + a*b
  | .accept => z

private def patternTerms (k : Kind) : List (Finset (Fin 3)) :=
  match k with
  | .equal3 => [∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}]
  | .input => [∅, {0}, {1}]
  | .zero => [∅, {0}]
  | .one => [{0}]
  | .add => [∅, {0}, {1}, {2}]
  | .mul => [∅, {0}, {1,2}]
  | .accept => [{0}]

private theorem pattern_distinct (k : Kind) : (patternTerms k).Nodup := by cases k <;> decide
private theorem small_terms (k : Kind) : ∀t∈patternTerms k,t.card≤2 := by cases k <;> decide

def mkFactor {N : Nat} (k : Kind) (s : Fin 3 ↪ Fin N) : ExplicitFactor N :=
  ⟨(patternTerms k).map (Finset.map s), (pattern_distinct k).map (Finset.map_injective s)⟩

private theorem covers {N : ℕ} (s : Fin 3 ↪ Fin N) (l : List (Finset (Fin 3))) (a : Finset (Fin N))
    (h : a⊆Finset.univ.map s) : l.foldl (fun a t=>a∪t.map s) a ⊆ Finset.univ.map s := by
  induction l generalizing a with
  | nil => exact h
  | cons t l ih => apply ih; exact Finset.union_subset h (Finset.map_subset_map.mpr (Finset.subset_univ t))

private theorem covered {N : ℕ} (k : Kind) (s : Fin 3 ↪ Fin N) :
    factorSupport (mkFactor k s)⊆Finset.univ.map s := by
  simpa only [factorSupport,mkFactor,List.foldl_map] using (covers s (patternTerms k) ∅ (Finset.empty_subset _))

theorem shape {N : Nat} (k : Kind) (s : Fin 3 ↪ Fin N) :
    (factorSupport (mkFactor k s)).card ≤ 3 ∧
      (∀ t ∈ (mkFactor k s).terms, t.card ≤ 2) ∧
      (mkFactor k s).terms.length ≤ 7 := by
  refine ⟨by simpa using Finset.card_le_card (covered k s),?_,?_⟩
  · intro t ht; obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    simpa using small_terms k u hu
  · simp only [mkFactor,List.length_map]; cases k <;> decide

theorem in_slots {N : Nat} (k : Kind) (s : Fin 3 ↪ Fin N) (v : Fin N)
    (hv : v ∈ factorSupport (mkFactor k s)) : ∃ i : Fin 3, s i = v := by
  obtain ⟨i,_,eq⟩:=Finset.mem_map.mp (covered k s hv); exact ⟨i,eq⟩

theorem factor_formula {N : Nat} (k : Kind) (s : Fin 3 ↪ Fin N) :
    factorPoly (mkFactor k s) =
      gateFormula k (MvPolynomial.X (s 0)) (MvPolynomial.X (s 1)) (MvPolynomial.X (s 2)) := by
  have h01 : (0 : Fin 3)≠1 := by decide
  have h02 : (0 : Fin 3)≠2 := by decide
  have h12 : (1 : Fin 3)≠2 := by decide
  cases k <;> simp [factorPoly, mkFactor, patternTerms, gateFormula, Finset.prod_map,
    Finset.prod_insert, h01,h02,h12]

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- BusNetwork
noncomputable section
open MvPolynomial
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2
variable {w q : ℕ}

def rowKind (g : Fin q→Kind) : Row w q→Kind := Sum.elim (fun _=>.equal3) g
def rowFactor (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) (r : Row w q) : ExplicitFactor (N w q) :=
  mkFactor (rowKind g r) (numbered s r)
def network (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) : K2Instance (N w q) where
  factors := (rows w q).map (rowFactor g s)
  valid := by
    constructor
    · intro f hf; obtain ⟨r,_,rfl⟩:=List.mem_map.mp hf
      exact ⟨(shape _ _).1,(shape _ _).2.1⟩
    · intro v; unfold variableFactorOccurrences; rw [List.countP_map]
      apply rows_charge (portCode.symm v); intro r h
      have mem : v∈factorSupport (rowFactor g s r) := of_decide_eq_true h
      obtain ⟨i,hi⟩:=in_slots _ _ _ mem
      have undo : slots s r i=portCode.symm v := portCode.injective (by simpa [numbered] using hi)
      rw [←undo]; exact in_near s r i

theorem network_length (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) : (network g s).factors.length=w*(3*q)+q := by simp [network,rows,row_card]
theorem network_bits (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) :
    k2EncodingBits (network g s).factors≤N w q+(w*(3*q)+q)+(w*(3*q)+q)*(1+7*(N w q+1)) := by
  let fs:=(network g s).factors
  have bounded : ∀f∈fs,f.terms.length≤7 := by intro f hf; obtain ⟨r,_,rfl⟩:=List.mem_map.mp hf; exact (shape _ _).2.2
  have walk (l : List (ExplicitFactor (N w q))) (z : ℕ) (h : ∀f∈l,f.terms.length≤7) :
      l.foldl (fun z f=>z+1+f.terms.length*(N w q+1)) z≤z+l.length*(1+7*(N w q+1)) := by
    induction l generalizing z with
    | nil=>simp
    | cons f l ih=>
      have a:=ih (z+1+f.terms.length*(N w q+1)) (fun t ht=>h t (by simp [ht]))
      have b:=Nat.mul_le_mul_right (N w q+1) (h f (by simp))
      refine a.trans ?_; rw [List.length_cons,Nat.succ_mul l.length]; omega
  unfold k2EncodingBits; rw [←network_length g s]
  exact Nat.add_le_add_left (by simpa using walk fs 0 bounded) _

theorem rowDegree {n : ℕ} (k : Kind) (s : Fin 3 ↪ Fin n) : (factorPoly (mkFactor k s)).totalDegree≤2 := by
  have l (i : Fin 3) : (X (s i) : Poly (Fin n)).totalDegree≤2 := by simp
  have m (i j : Fin 3) : ((X (s i) : Poly (Fin n))*X (s j)).totalDegree≤2 := (totalDegree_mul _ _).trans (by simp)
  have c : (1 : Poly (Fin n)).totalDegree≤2 := by simp
  have addD {u v : Poly (Fin n)} (hu : u.totalDegree≤2) (hv : v.totalDegree≤2) : (u+v).totalDegree≤2 := (totalDegree_add _ _).trans (max_le hu hv)
  rw [factor_formula]; cases k with
  | equal3 => exact addD (addD (addD (addD (addD (addD c (l 0)) (l 1)) (l 2)) (m 0 1)) (m 0 2)) (m 1 2)
  | input => exact addD (addD c (l 0)) (l 1)
  | zero => exact addD c (l 0)
  | one | accept => exact l 0
  | add => exact addD (addD (addD c (l 0)) (l 1)) (l 2)
  | mul => exact addD (addD c (l 0)) (m 1 2)

private theorem walkprod {n : ℕ} (l : List (ExplicitFactor n)) (z : Poly (Fin n)) :
    l.foldl (fun a f=>a*factorPoly f) z=z*(l.map factorPoly).prod := by
  induction l generalizing z with | nil=>simp | cons f l ih=>simp only [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem network_prod (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) :
    factorProduct (network g s).factors=((rows w q).map (fun r=>factorPoly (rowFactor g s r))).prod := by
  simp [network,factorProduct,walkprod,List.map_map,Function.comp_def]

theorem network_degree (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w) :
    (factorProduct (network g s).factors).totalDegree≤2*(w*(3*q)+q) := by
  have h (l : List (Row w q)) : (l.map (fun r=>factorPoly (rowFactor g s r))).prod.totalDegree≤2*l.length := by
    induction l with
    | nil=>simp
    | cons r l ih=>simp only [List.map_cons,List.prod_cons,List.length_cons]; exact (totalDegree_mul _ _).trans (by have:=rowDegree (rowKind g r) (numbered s r); change _≤2 at this; dsimp [rowFactor] at *; omega)
  rw [network_prod]; simpa [rows,row_card] using h (rows w q)

theorem factor_map {n : ℕ} {R : Type*} [CommSemiring R] (f : Poly (Fin n) →+* R) (k : Kind) (s : Fin 3 ↪ Fin n) :
    f (factorPoly (mkFactor k s))=gateFormula k (f (X (s 0))) (f (X (s 1))) (f (X (s 2))) := by
  rw [factor_formula]; cases k <;> simp [gateFormula]

private theorem f2_cases : ∀x:F2,x=0 ∨ x=1 := by decide
private theorem equal3_spec : ∀a b c:F2,gateFormula .equal3 a b c=1 → a=b ∧ a=c := by decide

theorem network_zero (g : Fin q→Kind) (s : Fin q→Fin 3→Fin w)
    (uns : ∀u:Fin w→F2, ¬∀r,gateFormula (g r) (u (s r 0)) (u (s r 1)) (u (s r 2))=1) :
    BooleanZero (factorProduct (network g s).factors) := by
  intro a; by_contra nz
  let f:=MvPolynomial.eval (boolPoint a); let v (p : Port w q) := boolPoint a (portCode p)
  let val (r : Row w q):=f (factorPoly (rowFactor g s r))
  have all (r : Row w q) : val r=1 := by
    rcases f2_cases (val r) with eq|eq
    · change f (factorProduct (network g s).factors)≠0 at nz; rw [network_prod,map_list_prod,List.map_map] at nz
      have mem : (0 : F2) ∈ (rows w q).map (fun t=>f (factorPoly (rowFactor g s t))) := List.mem_map.mpr ⟨r,by simp [rows],eq⟩
      exact False.elim (nz (List.prod_eq_zero mem))
    · exact eq
  have form (r : Row w q) : gateFormula (rowKind g r) (v (slots s r 0)) (v (slots s r 1)) (v (slots s r 2))=1 := by
    have h:=all r; change f (factorPoly (mkFactor _ _))=1 at h; rw [factor_map] at h; simpa [f,v,numbered] using h
  have step (j : Fin w) (k : Fin (3*q)) : v (.inl (j,k.castSucc))=v (.inl (j,k.succ)) ∧ v (.inl (j,k.castSucc))=v (.inr (j,k)) := by
    apply equal3_spec; simpa [rowKind,slots,splitter] using form (.inl (j,k))
  let u (j : Fin w):=v (.inl (j,0))
  have trunk (j : Fin w) (k : ℕ) (hk : k<3*q+1) : v (.inl (j,⟨k,hk⟩))=u j := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      have lim : k<3*q := by omega
      exact (step j ⟨k,lim⟩).1.symm.trans (ih (by omega))
  have leaf (j : Fin w) (k : Fin (3*q)) : v (.inr (j,k))=u j := (step j k).2.symm.trans (trunk _ _ (by omega))
  apply uns u; intro r; have h:=form (.inr r); change gateFormula (g r) (v (.inr _)) (v (.inr _)) (v (.inr _))=1 at h; simpa only [leaf] using h

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- CircuitNetwork
noncomputable section
open MvPolynomial
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2
open BooleanCorrectionIPSUniform.Wire (good bit tseitin tseitin_unsat origin force row_eval)
open BooleanCorrectionIPSUniform.Difference (shadow shadow_rule gateOp)
variable {n : ℕ}
abbrev BD := BooleanCorrectionIPSUniform.DAG
abbrev BG := BooleanCorrectionIPSUniform.Gate

def gKind (g : BG (Fin n)) : Kind := match g with
  | .input _=>.input | .zero=>.zero | .one=>.one | .add _ _=>.add | .mul _ _=>.mul

def kinds (P : BD (Fin n)) : Fin (P.gates.length+1)→Kind := Fin.cases .accept (fun j=>gKind P.gates[j.val])
def sources (P : BD (Fin n)) (o : Fin P.gates.length) : Fin (P.gates.length+1)→Fin 3→Fin (n+P.gates.length) :=
  Fin.cases (fun _=>Fin.natAdd n o) (fun j=>BooleanCorrectionIPSUniform.Wire.slots j P.gates[j.val])
def circ (P : BD (Fin n)) (o : Fin P.gates.length) := network (kinds P) (sources P o)

private theorem good_formula (g : BG (Fin n)) (r : Fin 3→Bool) :
    gateFormula (gKind g) (bit (r 0)) (bit (r 1)) (bit (r 2))=1 → good g r=true := by
  cases g <;> cases h:r 0 <;> cases a:r 1 <;> cases b:r 2 <;> simp [good,gKind,gateFormula,bit,h,a,b,CharTwo.add_self_eq_zero]
private def unbit (z : F2) := decide (z=1)
private theorem bit_unbit : ∀z:F2,bit (unbit z)=z := by decide

theorem circ_zero (P : BD (Fin n)) (o : Fin P.gates.length) (hz : BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly P o.val)) :
    K2BooleanZero (circ P o) := by
  apply network_zero; intro u rules; let a:=unbit ∘ u
  have ac : a (Fin.natAdd n o)=true := by
    have z:=rules 0; change u (Fin.natAdd n o)=1 at z; simp [a,unbit,z]
  have ok (j : Fin P.gates.length) : good P.gates[j.val] (a ∘ BooleanCorrectionIPSUniform.Wire.slots j P.gates[j.val])=true := by
    apply good_formula; simpa only [kinds,sources,Fin.cases_succ,Function.comp_apply,a,bit_unbit] using rules j.succ
  obtain ⟨idx,hbad⟩:=tseitin_unsat P o hz a
  let C:=(tseitin P o)[idx.val]
  change (eval (BooleanCorrectionIPSUniform.boolPoint a)) (BooleanCorrectionIPSUniform.clausePolynomial C)=1 at hbad
  rcases (origin P o C).mp (List.getElem_mem idx.isLt) with h|⟨j,r,bad,h⟩
  · rw [h] at hbad; simpa [force,BooleanCorrectionIPSUniform.clausePolynomial,BooleanCorrectionIPSUniform.literalFalsity,BooleanCorrectionIPSUniform.boolPoint,ac,CharTwo.add_self_eq_zero] using hbad
  · rw [h,row_eval] at hbad; split at hbad
    · next same => have eq : a ∘ BooleanCorrectionIPSUniform.Wire.slots j P.gates[j.val]=r := funext same; rw [←eq,ok] at bad; contradiction
    · simpa using hbad

/-- Substitute the same original wire polynomial in every copy on its trunk. -/
def wireOf {w q : ℕ} : Port w q → Fin w := Sum.elim Prod.fst Prod.fst
def wireSub (P : BD (Fin n)) (i : Fin (N (n+P.gates.length) (P.gates.length+1))) : Poly (Fin n) := shadow P (wireOf (portCode.symm i))
def splitList (P : BD (Fin n)) : List (Fin (n+P.gates.length)) :=
  (Finset.univ : Finset (Fin (n+P.gates.length) × Fin (3*(P.gates.length+1)))).toList.map Prod.fst

theorem splitList_len (P : BD (Fin n)) : (splitList P).length=(n+P.gates.length)*(3*(P.gates.length+1)) := by simp [splitList]

private theorem exact_gate (g : BG (Fin n)) (z a b : Poly (Fin n)) (h : z=gateOp g a b) : gateFormula (gKind g) z a b=1 := by
  subst z; cases g <;> simp [gKind,gateOp,gateFormula,CharTwo.add_self_eq_zero,add_assoc]
  rw [show a+(b+(a+b))=(a+b)+(a+b) by ac_rfl,CharTwo.add_self_eq_zero]

private theorem exact_split (p : Poly (Fin n)) : gateFormula .equal3 p p p=1+(p^2+p) := by
  simp only [gateFormula,pow_two]; calc _ = 1+(p+p)+(p*p+p*p)+(p*p+p) := by ring
                                      _ = _ := by simp [CharTwo.add_self_eq_zero]

theorem circ_substitution (P : BD (Fin n)) (o : Fin P.gates.length) :
    aeval (wireSub P) (factorProduct (circ P o).factors)=BooleanCorrectionIPSUniform.dagPoly P o.val*
      ((splitList P).map (fun j=>1+((shadow P j)^2+shadow P j))).prod := by
  let s:=sources P o; let g:=kinds P
  let ev:=(aeval (wireSub P) : Poly _ →ₐ[F2] Poly (Fin n))
  let z (r : Row (n+P.gates.length) (P.gates.length+1)):=ev (factorPoly (rowFactor g s r))
  have form (r : Row (n+P.gates.length) (P.gates.length+1)) : z r=gateFormula (rowKind g r)
      (shadow P (wireOf (slots s r 0))) (shadow P (wireOf (slots s r 1))) (shadow P (wireOf (slots s r 2))) := by
    have h:=factor_map ev.toRingHom (rowKind g r) (numbered s r); simpa [ev,wireSub,numbered,z,rowFactor] using h
  have sp (j : Fin (n+P.gates.length) × Fin (3*(P.gates.length+1))) : z (.inl j)=1+((shadow P j.1)^2+shadow P j.1) := by
    rcases j with ⟨i,k⟩; rw [form]; exact exact_split _
  have co : z (.inr 0)=BooleanCorrectionIPSUniform.dagPoly P o.val := by rw [form]; change shadow P (Fin.natAdd n o)=_; exact Fin.addCases_right o
  have gc (j : Fin P.gates.length) : z (.inr j.succ)=1 := by
    rw [form]; apply exact_gate P.gates[j.val]; exact shadow_rule P j
  change ev (factorProduct (network g s).factors)=_
  rw [network_prod,map_list_prod,List.map_map]; change ((rows _ _).map z).prod=_
  rw [rows,Finset.prod_map_toList,Fintype.prod_sum_type,Fin.prod_univ_succ]
  change (∏j,z (.inl j))*(z (.inr 0)*∏j:Fin P.gates.length,z (.inr j.succ))=_
  rw [co]
  simp only [sp,gc,Finset.prod_const_one,mul_one,splitList,List.map_map,Finset.prod_map_toList,Function.comp_apply]; exact mul_comm _ _

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- SplitterCancellation
noncomputable section
open MvPolynomial
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2
open BooleanCorrectionIPSUniform (boolAxiom)
open BooleanCorrectionIPSUniform.HomLift BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.Difference

private theorem delta {n : ℕ} (p u e : Poly (Fin n)) : (1+e)*(p*u+p)+p*e=p*((1+e)*u)+p := by
  calc _ = p*((1+e)*u)+p+(p*e+p*e) := by ring
       _ = _ := by simp [CharTwo.add_self_eq_zero]

/-- Cost per splitter: compute 1+e once, then update the whole coefficient
    vector by (1+e) * old + p * correction(e). No formula unfolding. -/
theorem cancel_splitters {α : Type*} {n : ℕ} (F : Fin n→Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n)) (p : Poly (Fin n)) (e : α→Poly (Fin n)) (b d cap : ℕ)
    (hp : Has T p) (pz : Has T 0) (po : Has T 1) (pd : p.totalDegree≤d)
    (he : ∀i, Has T (e i)) (de : ∀i,(e i).totalDegree≤d) (re : ∀i,rep F T (e i) b)
    (l : List α) (hcap : b+l.length*d+d≤cap) :
    ∃U, More T U cap (l.length*(1+3*n)) ∧ rep F U (p*(l.map (fun i=>1+e i)).prod+p) (b+l.length*d) := by
  induction l with
  | nil=>refine ⟨T,by simpa using More.refl T cap,?_⟩; simpa [CharTwo.add_self_eq_zero] using (rep_zero (F:=F) (b:=b) pz)
  | cons i l ih=>
    have len : (i::l).length*d=l.length*d+d := Nat.succ_mul _ _
    obtain ⟨V,hv,vr⟩:=ih (by rw [len] at hcap; omega)
    have ed : (1+e i).totalDegree≤d := (totalDegree_add _ _).trans (max_le (by simp) (de i))
    obtain ⟨A,ea,ha⟩:=put_add (hv.keep po) (hv.keep (he i)) (ed.trans (by omega : d≤cap))
    have keep:=hv.thenDo ea
    obtain ⟨U,eu,ru⟩:=rep_mix ha (keep.keep hp) ed pd (rep_push vr ea (le_refl _)) (rep_push (re i) keep (by omega : b≤b+l.length*d))
      (by rw [len] at hcap; omega : d+(b+l.length*d)≤cap)
    refine ⟨U,?_,?_⟩
    · simpa only [List.length_cons,Nat.succ_mul,Nat.mul_comm 3 n,Nat.add_assoc] using keep.thenDo eu
    · rw [delta] at ru; simpa only [List.map_cons,List.prod_cons,len,show d+(b+l.length*d)=b+(l.length*d+d) by omega] using ru

theorem select_coefficients {n b : ℕ} {v : Poly (Fin n)} {T : BooleanCorrectionIPSUniform.DAG (Fin n)} (r : rep (boolAxiom (n:=n)) T v b) :
    ∃Q : BooleanCorrectionIPSUniform.DAG (Fin n),Q.outputs.length=n ∧
      v=∑i:Fin n,boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 ∧
      (∀i:Fin n,((BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0).totalDegree≤b) ∧ Q.gates.length=T.gates.length := by
  obtain ⟨f,h,hf⟩:=r; let ix (i : Fin n):=Classical.choose (hf i).1
  have spec (i : Fin n) : ix i<T.gates.length ∧ BooleanCorrectionIPSUniform.dagPoly T (ix i)=f i := Classical.choose_spec (hf i).1
  let Q : BooleanCorrectionIPSUniform.DAG (Fin n):={T with outputs:=List.ofFn ix,outputsValid:=by intro k hk; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hk; exact (spec i).1}
  have get (i : Fin n) : (BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0=f i := by
    change ((List.ofFn ix).map (BooleanCorrectionIPSUniform.dagPoly T)).getD i.val 0=f i
    rw [List.map_ofFn]; simpa [List.getD,List.getElem?_ofFn,i.isLt] using (spec i).2
  exact ⟨Q,by simp [Q],by simpa only [get] using h,fun i=>get i ▸ (hf i).2,rfl⟩

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- RecoverNetwork
noncomputable section
open MvPolynomial
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2
open BooleanCorrectionIPSUniform (boolAxiom)
open BooleanCorrectionIPSUniform.HomLift BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.Difference

private theorem transport {n b c : ℕ} {T U : BD (Fin n)} {v : Poly (Fin n)} (r : rep (boolAxiom (n:=n)) T v b) (keep : ∀p,Has T p→Has U p) (le : b≤c) : rep (boolAxiom (n:=n)) U v c := by
  obtain ⟨f,h,hf⟩:=r; exact ⟨f,h,fun i=>⟨keep _ (hf i).1,(hf i).2.trans le⟩⟩

def splitCount (n g : ℕ) := (n+g)*(3*(g+1))
def recoveryGates (n g pull : ℕ) := shadowBudget n g+splitCount n g*(1+3*n)+pull+n
def recoveryDegree (n g d out : ℕ) := g*(2*d)+splitCount n g*(2*(d+1))+out

theorem recover {n : ℕ} (P : BD (Fin n)) (o : Fin P.gates.length) (d pull out : ℕ) (sm : Small P d)
    (run : ∀T : BD (Fin n), Has T 0 → (∀i,Has T (wireSub P i)) →
      (∀i,rep (boolAxiom (n:=n)) T ((wireSub P i)^2+wireSub P i) (P.gates.length*(2*d))) →
      ∃V : BD (Fin n), V.gates.length≤T.gates.length+pull ∧ (∀p,Has T p→Has V p) ∧
        rep (boolAxiom (n:=n)) V (aeval (wireSub P) (factorProduct (circ P o).factors)) out) :
    ∃Q : BD (Fin n),Q.outputs.length=n ∧
      BooleanCorrectionIPSUniform.CorrectionIdentity P o.val Q ∧
      (∀j : Fin n,((BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD j.val 0).totalDegree≤recoveryDegree n P.gates.length d out) ∧
      Q.gates.length≤recoveryGates n P.gates.length pull := by
  let G:=P.gates.length; let b:=G*(2*d); let D:=2*(d+1); let l:=splitList P
  let p:=BooleanCorrectionIPSUniform.dagPoly P o.val; let e (i : Fin (n+P.gates.length)):=(shadow P i)^2+shadow P i
  have ll : l.length=splitCount n G := splitList_len P
  have pshadow : shadow P (Fin.natAdd n o)=p := Fin.addCases_right o
  obtain ⟨T,size,z,one,tab⟩:=shadow_table P d sm
  have hd (i : Fin (n+P.gates.length)) : (e i).totalDegree≤D := by
    have a:=shadow_degree P sm i
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ a)) (a.trans (by dsimp [D]; omega)))
  have hp : Has T p := pshadow ▸ (tab (Fin.natAdd n o)).1
  obtain ⟨U,eu,delta⟩:=cancel_splitters boolAxiom T p e b D (b+l.length*D+D) hp z one ((sm _ o.isLt).trans (by dsimp [D]; omega))
    (fun i=>(tab i).2.1) hd (fun i=>(tab i).2.2) l le_rfl
  obtain ⟨V,sz,keep,r⟩:=run U (eu.keep z) (fun i=>eu.keep (tab (wireOf (portCode.symm i))).1)
    (fun i=>rep_push (tab (wireOf (portCode.symm i))).2.2 eu le_rfl)
  let lim:=b+l.length*D+out
  have sub : aeval (wireSub P) (factorProduct (circ P o).factors)=p*(l.map (fun i=>1+e i)).prod := circ_substitution P o
  rw [sub] at r
  obtain ⟨W,ew,res⟩:=rep_add (transport delta keep (by dsimp [lim]; omega : b+l.length*D≤lim))
    (transport r (fun _ h=>h) (by dsimp [lim]; omega : out≤lim)) (le_refl lim)
  have eq (u : Poly (Fin n)) : u+p+u=p := by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [eq] at res; obtain ⟨Q,ql,hq,deg,len⟩:=select_coefficients res
  refine ⟨Q,ql,hq,?_,?_⟩
  · simpa only [lim,b,D,ll,recoveryDegree,G] using deg
  · have a:=ew.cost; have c:=eu.cost; rw [ll] at c; dsimp only [recoveryGates,G] at *; omega

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- GeneralToK2
noncomputable section
namespace IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer
open BooleanCorrectionIPSUniform.Construction
open MvPolynomial
private def mon {n : ℕ} : List (Fin n)→Expr (Fin n)
  | []=>.one | i::l=>.mul (.input i) (mon l)
private def sumTerms {n : ℕ} : List (Finset (Fin n))→Expr (Fin n)
  | []=>.add .one .one | s::l=>.add (mon s.toList) (sumTerms l)
private def prodFactors {n : ℕ} : List (ExplicitFactor n)→Expr (Fin n)
  | []=>.one | f::l=>.mul (sumTerms f.terms) (prodFactors l)
private theorem mp {n : ℕ} (l : List (Fin n)) : (mon l).poly=(l.map (fun i=>(X i : Poly (Fin n)))).prod := by induction l with | nil=>rfl | cons i l ih=>simp [mon,Expr.poly,ih]
private theorem sp {n : ℕ} (l : List (Finset (Fin n))) (a : Poly (Fin n)) :
    l.foldl (fun p s=>p+s.prod (fun i=>X i)) a=a+(sumTerms l).poly := by
  induction l generalizing a with
  | nil=>simp [sumTerms,Expr.poly,CharTwo.add_self_eq_zero]
  | cons s l ih=>simp only [List.foldl_cons,ih,sumTerms,Expr.poly,mp,Finset.prod_map_toList,add_assoc]
private theorem pp {n : ℕ} (l : List (ExplicitFactor n)) (a : Poly (Fin n)) :
    l.foldl (fun p f=>p*factorPoly f) a=a*(prodFactors l).poly := by
  induction l generalizing a with
  | nil=>simp [prodFactors,Expr.poly]
  | cons f l ih=>rw [List.foldl_cons,ih]; simp [prodFactors,Expr.poly,factorPoly,sp,mul_assoc]
private theorem ml {n : ℕ} (l : List (Fin n)) : (mon l).size=1+2*l.length := by induction l with | nil=>rfl | cons i l ih=>simp [mon,Expr.size,ih]; omega
private theorem sl {n : ℕ} (l : List (Finset (Fin n))) (h : ∀s∈l,s.card≤2) : (sumTerms l).size≤3+6*l.length := by
  induction l with
  | nil=>rfl
  | cons s l ih=>have hs:=h s (by simp); have lim:=ih (fun t ht=>h t (by simp [ht])); simp [sumTerms,Expr.size,ml]; omega
private theorem pl {n : ℕ} (l : List (ExplicitFactor n)) (h : ∀f∈l,∀s∈f.terms,s.card≤2) :
    (prodFactors l).size≤1+4*l.length+6*(l.map (fun f=>f.terms.length)).sum := by
  induction l with
  | nil=>simp [prodFactors,Expr.size]
  | cons f l ih=>have hs:=sl _ (h f (by simp)); have lim:=ih (fun t ht=>h t (by simp [ht])); simp [prodFactors,Expr.size]; omega
private theorem charged {n : ℕ} (l : List (ExplicitFactor n)) : (l.map (fun f=>f.terms.length)).sum≤k2EncodingBits l := by
  have go (ls : List (ExplicitFactor n)) (z : ℕ) : z+(ls.map (fun f=>f.terms.length)).sum≤ls.foldl (fun z f=>z+1+f.terms.length*(n+1)) z := by
    induction ls generalizing z with
    | nil=>simp
    | cons f ls ih=>have a:=ih (z+1+f.terms.length*(n+1)); simp only [List.foldl_cons,List.map_cons,List.sum_cons]; rw [Nat.mul_succ] at a ⊢; omega
  exact (by simpa using go l 0 : (l.map (fun f=>f.terms.length)).sum≤_).trans (show _≤k2EncodingBits l by unfold k2EncodingBits; omega)

theorem general_to_k2 : GeneralBooleanCorrectionExact→K2BooleanCorrectionExact := by
  intro h; obtain ⟨k,c,h⟩:=correction_iff.mp h
  let x:=Bound.X; let g:=(Bound.num 1).plus ((Bound.num 10).times x)
  let enc:=((x.plus ((Bound.num 2).times g)).plus (Bound.num 4)).power 2
  let z:=((((x.plus enc).plus x).plus (Bound.num 1)).power k).times (Bound.num c)
  refine ⟨z.k,z.c,?_⟩; intro n I hz
  let B:=n+k2EncodingBits I.factors+(factorProduct I.factors).totalDegree+1
  have hn : n≤B := by dsimp [B]; omega
  have hm : I.factors.length≤B := by dsimp [B,k2EncodingBits]; omega
  have ht : (I.factors.map (fun f=>f.terms.length)).sum≤B := (charged _).trans (by dsimp [B]; omega)
  have hd : (factorProduct I.factors).totalDegree≤B := by dsimp [B]; omega
  have hb : 1≤B := by dsimp [B]; omega
  obtain ⟨P,o,ho,hp,lg,out⟩:=Expr.compile (prodFactors I.factors)
  have pe : BooleanCorrectionIPSUniform.dagPoly P o=factorProduct I.factors := by rw [hp]; simpa [factorProduct] using (pp I.factors 1).symm
  have gb : P.gates.length≤g.f B := by rw [lg]; have:=pl I.factors (fun f hf=>(I.valid.1 f hf).2); change _≤1+10*B; omega
  have e : BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val≤enc.f B := by
    apply (encoding_bound P Fin.val n (fun i=>i.isLt.le)).trans; rw [out]; change (n+2*P.gates.length+1+3)^2≤(B+2*g.f B+4)^2; exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨Q,ql,eq,dq,cq⟩:=h n P o ho (pe ▸ hz)
  have major : (n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+(BooleanCorrectionIPSUniform.dagPoly P o).totalDegree+1)^k*c≤z.f B := by
    rw [pe]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+(factorProduct I.factors).totalDegree+1≤B+enc.f B+B+1 by omega) k)
  refine ⟨fromBase Q,ql,?_,?_,?_⟩
  · change BooleanCorrectionIPSUniform.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 at eq
    change factorProduct I.factors=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(dagOutputsPoly (fromBase Q)).getD i.val 0; rw [from_outs]; rwa [pe] at eq
  · intro i; rw [from_outs]; exact (dq i).trans (major.trans (z.ok B hb))
  · rw [from_cost]; exact cq.trans (major.trans (z.ok B hb))

end IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer

-- UniformNetworkBound
noncomputable section
open MvPolynomial
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2
open GeneralCoreTransfer
open BooleanCorrectionIPSUniform (boolAxiom)
open BooleanCorrectionIPSUniform.HomLift BooleanCorrectionIPSUniform.Construction BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.Difference

local instance bn (n : ℕ) : OfNat Bound n := ⟨Bound.num n⟩
local instance : Add Bound := ⟨Bound.plus⟩
local instance : Mul Bound := ⟨Bound.times⟩
local instance : Pow Bound ℕ := ⟨Bound.power⟩

def pullNodes (n v e : ℕ) := (v+1)*(10+10*(1+e*((e+1)*(2*e+3))+(e+2))+10*(n+1))

theorem uniform_from_lift
    (lift : ∀{n v : ℕ} (Q : DAG (Fin v)) (h : Poly (Fin v)) (x : Fin v→Poly (Fin n)) (e d b : ℕ),
      Q.outputs.length=v → CorrectionIdentity h Q → dagEncodingBits Q Fin.val≤e →
      (∀i:Fin v,((dagOutputsPoly Q).getD i.val 0).totalDegree≤e) → (∀i,(x i).totalDegree≤d) →
      ∀T : BD (Fin n),Has T 0 → (∀i,Has T (x i)) → (∀i,rep (boolAxiom (n:=n)) T ((x i)^2+x i) b) →
      ∃U : BD (Fin n),U.gates.length≤T.gates.length+pullNodes n v e ∧ (∀p,Has T p→Has U p) ∧ rep (boolAxiom (n:=n)) U (aeval x h) (b+e*d)) :
    K2BooleanCorrectionExact→GeneralBooleanCorrectionExact := by
  rintro ⟨k,c,k2⟩; apply correction_iff.mpr
  let x:=Bound.X; let g:Bound:=1+x*((x+1)*(2*x+3))+(x+2)
  let w:Bound:=x+g; let q:Bound:=g+1; let m:Bound:=w*(3*q)+q; let v:Bound:=w*(3*q+1)+w*(3*q)
  let input:Bound:=v+(v+m+m*(1+7*(v+1)))+2*m+1; let e:Bound:=input^k*Bound.num c
  let pull:Bound:=(v+1)*(10+10*(1+e*((e+1)*(2*e+3))+(e+2))+10*(x+1))
  let shadowB:Bound:=g+2+g+g*(x*3)+x+(x+g)*2
  let nodes:Bound:=shadowB+w*(3*q)*(1+3*x)+pull+x
  let bits:Bound:=(x+2*nodes+x+3)^(2:ℕ)
  let out:Bound:=g*(2*x)+e*(x+1); let cap:Bound:=g*(2*x)+w*(3*q)*(2*(x+1))+out+bits
  refine ⟨cap.k,cap.c,?_⟩; intro n P o _ hz
  let d:=(BooleanCorrectionIPSUniform.dagPoly P o).totalDegree; let B:=n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+d+1
  have pos : 1≤B := by dsimp [B]; omega
  have hn : n≤B := by dsimp [B]; omega
  have hd : d≤B := by dsimp [B]; omega
  have pg : P.gates.length≤B := (gates_le_bits P Fin.val).trans (by dsimp [B]; omega)
  obtain ⟨R,u,hu,_,same,sm,gl⟩:=bounded_circuit P o d le_rfl
  let i : Fin R.gates.length:=⟨u,R.outputsValid u hu⟩; let I:=circ R i
  have hg : R.gates.length≤g.f B := by apply gl.trans; change _≤1+B*((B+1)*(2*B+3))+(B+2); gcongr
  have hw : n+R.gates.length≤w.f B := Nat.add_le_add hn hg
  have hq : R.gates.length+1≤q.f B := Nat.add_le_add_right hg _
  have hm : (n+R.gates.length)*(3*(R.gates.length+1))+(R.gates.length+1)≤m.f B := by change _≤w.f B*(3*q.f B)+q.f B; gcongr
  have hv : N (n+R.gates.length) (R.gates.length+1)≤v.f B := by rw [port_card]; change _≤w.f B*(3*q.f B+1)+w.f B*(3*q.f B); gcongr
  have henc : k2EncodingBits I.factors≤v.f B+m.f B+m.f B*(1+7*(v.f B+1)) := by apply (network_bits (kinds R) (sources R i)).trans; gcongr
  have hdeg : (factorProduct I.factors).totalDegree≤2*m.f B := (network_degree _ _).trans (Nat.mul_le_mul_left _ hm)
  have inputB : N (n+R.gates.length) (R.gates.length+1)+k2EncodingBits I.factors+(factorProduct I.factors).totalDegree+1 ≤ input.f B := by change _≤v.f B+(v.f B+m.f B+m.f B*(1+7*(v.f B+1)))+2*m.f B+1; omega
  let E:=(N (n+R.gates.length) (R.gates.length+1)+k2EncodingBits I.factors+(factorProduct I.factors).totalDegree+1)^k*c
  have he : E≤e.f B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inputB k)
  have rz : BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly R u) := same ▸ hz
  obtain ⟨Q,ql,eq,dq,size⟩:=k2 _ I (circ_zero R i rz)
  obtain ⟨S,sl,eq',ds,sg⟩:=recover R i d (pullNodes n _ E) (R.gates.length*(2*d)+E*(d+1)) sm
    (lift Q _ (wireSub R) E (d+1) _ ql eq size dq (fun j=>shadow_degree R sm _) )
  have hpull : pullNodes n (N (n+R.gates.length) (R.gates.length+1)) E≤pull.f B := by
    unfold pullNodes; change _≤(v.f B+1)*(10+10*(1+e.f B*((e.f B+1)*(2*e.f B+3))+(e.f B+2))+10*(B+1)); gcongr
  have sh : shadowBudget n R.gates.length≤shadowB.f B := by unfold shadowBudget; change _≤g.f B+2+g.f B+g.f B*(B*3)+B+(B+g.f B)*2; gcongr
  have sp : splitCount n R.gates.length≤w.f B*(3*q.f B) := by unfold splitCount; gcongr
  have gs : S.gates.length≤nodes.f B := by apply sg.trans; unfold recoveryGates; change _≤shadowB.f B+w.f B*(3*q.f B)*(1+3*B)+pull.f B+B; gcongr
  have bs : BooleanCorrectionIPSUniform.dagEncodingBits S Fin.val≤bits.f B := by apply (encoding_bound S Fin.val n (fun j=>j.isLt.le)).trans; rw [sl]; change _≤(B+2*nodes.f B+B+3)^2; gcongr
  have outB : R.gates.length*(2*d)+E*(d+1)≤out.f B := by change _≤g.f B*(2*B)+e.f B*(B+1); gcongr
  have deg : recoveryDegree n R.gates.length d (R.gates.length*(2*d)+E*(d+1))≤g.f B*(2*B)+w.f B*(3*q.f B)*(2*(B+1))+out.f B := by unfold recoveryDegree; gcongr
  refine ⟨S,sl,?_,?_,?_⟩
  · change BooleanCorrectionIPSUniform.dagPoly R u=_ at eq'; rwa [same] at eq'
  · intro j; apply (ds j).trans (deg.trans (?_ : _≤cap.f B) |>.trans (cap.ok B pos)); exact Nat.le_add_right _ _
  · exact bs.trans ((Nat.le_add_left _ _).trans (cap.ok B pos))

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- K2Pullback
noncomputable section
set_option maxHeartbeats 1000000
open MvPolynomial

namespace IPSToQuadraticTwoOccurrenceFactorCore.K2

/-- Compile one selected K₂ output at its own degree bound, then substitute the
input vector.  The circuit cost is charged per selected output, not against the
possibly much larger degrees of intermediate gates in the original DAG. -/
theorem substituted_output
    {N n : ℕ} (Q : IPSToQuadraticTwoOccurrenceFactorCore.DAG (Fin N))
    (houtputs : Q.outputs.length = N) (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e i : ℕ)
    (hi : i < N)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e) :
    ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
      BooleanCorrectionIPSUniform.HomLift.More T U (e * d)
        (1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)) ∧
      BooleanCorrectionIPSUniform.Construction.Expr.Has U
        (MvPolynomial.aeval x ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD i 0)) := by
  let P := IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.toBase Q
  let o := Q.outputs.getD i 0
  have hout : i < Q.outputs.length := by simpa [houtputs] using hi
  have hget : (IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD i 0 =
      IPSToQuadraticTwoOccurrenceFactorCore.dagPoly Q o := by
    simp [IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly, o,
      List.getD, List.getElem?_eq_getElem hout]
  have hp : (BooleanCorrectionIPSUniform.dagPoly P o).totalDegree ≤ e := by
    rw [IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.poly_preserve]
    rw [← hget]
    exact hdegree ⟨i, by simpa [houtputs] using hi⟩
  obtain ⟨C, u, hu, houtputsC, heq, hsmall, hcost⟩ :=
    BooleanCorrectionIPSUniform.HomLift.bounded_circuit P o e hp
  have hsubdegree : ∀ j : Fin N, (x j).totalDegree ≤ d := hxdeg
  obtain ⟨U, hmore, hhas⟩ :=
    BooleanCorrectionIPSUniform.Difference.substitute_wires C T e d hsmall x
      hsubdegree hxhas
  refine ⟨U, ?_, ?_⟩
  · have hPgates : P.gates.length = Q.gates.length := by
      simp [P, IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.toBase]
    have hcost' : C.gates.length ≤
        1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2) := by
      rw [← hPgates]
      exact hcost
    exact hmore.widen hcost'
  · have hu' : u < C.gates.length := C.outputsValid u (by simpa [houtputsC] using hu)
    have hvalue := hhas u hu'
    change BooleanCorrectionIPSUniform.Construction.Expr.Has U
      (BooleanCorrectionIPSUniform.Difference.substitutedValue C x u) at hvalue
    rw [BooleanCorrectionIPSUniform.Difference.substitutedValue, heq,
      IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.poly_preserve,
      ← hget] at hvalue
    exact hvalue

/-- Compile and substitute every declared output.  The bound is linear in the
number of selected outputs, including the empty-output case. -/
theorem substituted_outputs
    {N n : ℕ} (Q : IPSToQuadraticTwoOccurrenceFactorCore.DAG (Fin N))
    (houtputs : Q.outputs.length = N) (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e : ℕ)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e) :
    ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
      BooleanCorrectionIPSUniform.HomLift.More T U (e * d)
        (N * (1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2))) ∧
      ∀ j : Fin N,
        BooleanCorrectionIPSUniform.Construction.Expr.Has U
          (MvPolynomial.aeval x
            ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0)) := by
  let oneCost := 1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)
  have go (k : ℕ) (hk : k ≤ N) :
      ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
        BooleanCorrectionIPSUniform.HomLift.More T U (e * d) (k * oneCost) ∧
        ∀ j : Fin N, j.val < k →
          BooleanCorrectionIPSUniform.Construction.Expr.Has U
            (MvPolynomial.aeval x
              ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0)) := by
    induction k with
    | zero =>
        refine ⟨T, ?_, ?_⟩
        · simpa using
            (BooleanCorrectionIPSUniform.HomLift.More.refl T (e * d))
        · simp
    | succ k ih =>
        obtain ⟨U, oldMore, oldHas⟩ := ih (by omega)
        have hix : k < N := by omega
        obtain ⟨V, stepMore, here⟩ :=
          substituted_output Q houtputs x U d e k hix hxdeg
            (fun j => oldMore.keep (hxhas j)) hdegree
        refine ⟨V, ?_, ?_⟩
        · simpa [Nat.succ_mul, oneCost, Nat.add_comm] using
            oldMore.thenDo stepMore
        · intro j hj
          by_cases heq : j.val = k
          · have jeq : j = ⟨k, hix⟩ := Fin.ext heq
            simpa [jeq] using here
          · exact stepMore.keep (oldHas j (by omega))
  obtain ⟨U, ext, all⟩ := go N le_rfl
  exact ⟨U, by simpa [oneCost] using ext, fun j => all j j.isLt⟩

/-- Pull a K₂ correction identity back through a bounded vector map.  The
coefficient degree budget is the input budget plus the substituted-output
degree, while the gate budget is explicit and polynomial in the source size. -/
theorem correction_pullback
    {N n : ℕ} (v : Poly (Fin N))
    (Q : IPSToQuadraticTwoOccurrenceFactorCore.DAG (Fin N))
    (houtputs : Q.outputs.length = N)
    (hid : IPSToQuadraticTwoOccurrenceFactorCore.CorrectionIdentity v Q)
    (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e b : ℕ)
    (hzero : BooleanCorrectionIPSUniform.Construction.Expr.Has T 0)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e)
    (haxiom : ∀ j : Fin N,
      BooleanCorrectionIPSUniform.Difference.rep
        (fun i : Fin n => BooleanCorrectionIPSUniform.boolAxiom i) T
        ((x j)^2 + x j) b) :
    ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
      U.gates.length ≤ T.gates.length +
        (N * (1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)) + N * (2 * n)) ∧
      (∀p,BooleanCorrectionIPSUniform.Construction.Expr.Has T p→BooleanCorrectionIPSUniform.Construction.Expr.Has U p) ∧
      BooleanCorrectionIPSUniform.Difference.rep
        (fun i : Fin n => BooleanCorrectionIPSUniform.boolAxiom i) U
        (MvPolynomial.aeval x v) (b + e * d) := by
  let F : Fin N → Poly (Fin n) :=
    fun j => MvPolynomial.aeval x
      ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0)
  let cap := b + e * d
  let oneCost := 1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)
  obtain ⟨T₀, initial, outHas⟩ :=
    substituted_outputs Q houtputs x T d e hxdeg hxhas hdegree
  have outDegree (j : Fin N) : (F j).totalDegree ≤ e * d := by
    dsimp [F]
    exact (BooleanCorrectionIPSUniform.Difference.totalDegree_aeval_le_mul
      x d hxdeg ((IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0)).trans
      (Nat.mul_le_mul_right d (hdegree j))
  have sumBuild (s : Finset (Fin N)) :
      ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
        BooleanCorrectionIPSUniform.HomLift.More T₀ U cap (s.card * (2 * n)) ∧
        BooleanCorrectionIPSUniform.Difference.rep
          (fun i : Fin n => BooleanCorrectionIPSUniform.boolAxiom i) U
          (∑ j ∈ s, ((x j)^2 + x j) * F j) cap := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨T₀, ?_, ?_⟩
        · simpa using BooleanCorrectionIPSUniform.HomLift.More.refl T₀ cap
        · simpa using BooleanCorrectionIPSUniform.Difference.rep_zero
            (F := fun i : Fin n => BooleanCorrectionIPSUniform.boolAxiom i)
            (T := T₀) (b := cap) (initial.keep hzero)
    | @insert j s hjs ih =>
        obtain ⟨U, eold, oldRep⟩ := ih
        have axRep := BooleanCorrectionIPSUniform.Difference.rep_push
          (haxiom j) initial (by rfl)
        have hjHas : BooleanCorrectionIPSUniform.Construction.Expr.Has U (F j) :=
          eold.keep (outHas j)
        have scaleBound : e * d + b ≤ cap := by
          change e * d + b ≤ b + e * d
          omega
        have axRepU := BooleanCorrectionIPSUniform.Difference.rep_push axRep eold (by rfl)
        obtain ⟨A, escale, termRep⟩ :=
          BooleanCorrectionIPSUniform.Difference.rep_scale hjHas (outDegree j) axRepU
            scaleBound
        have oldAtA := BooleanCorrectionIPSUniform.Difference.rep_push oldRep escale (by rfl)
        obtain ⟨V, eadd, combined⟩ :=
          BooleanCorrectionIPSUniform.Difference.rep_add oldAtA
            (BooleanCorrectionIPSUniform.Difference.rep_push termRep
              (BooleanCorrectionIPSUniform.HomLift.More.refl A cap)
              (by change e * d + b ≤ b + e * d; omega))
            (by rfl)
        refine ⟨V, ?_, ?_⟩
        · have hcost := eold.thenDo (escale.thenDo eadd)
          have hcard : (insert j s).card = s.card + 1 := by simp [hjs]
          rw [hcard, Nat.succ_mul]
          have hc : s.card * (2 * n) + (n + n) ≤
              s.card * (2 * n) + 2 * n := by omega
          exact hcost.widen hc
        · simpa [F, Finset.sum_insert hjs, add_comm, mul_comm] using combined
  obtain ⟨U, eacc, finalRep⟩ := sumBuild Finset.univ
  have hsum : MvPolynomial.aeval x v =
      ∑ j : Fin N, ((x j)^2 + x j) * F j := by
    change v = ∑ j : Fin N,
      BooleanCorrectionIPSUniform.boolAxiom j *
        (IPSToQuadraticTwoOccurrenceFactorCore.dagOutputsPoly Q).getD j.val 0 at hid
    have h := congrArg (MvPolynomial.aeval x) hid
    simpa [F, BooleanCorrectionIPSUniform.boolAxiom, MvPolynomial.aeval_def,
      pow_two] using h
  refine ⟨U, ?_, fun _ h=>eacc.keep (initial.keep h), ?_⟩
  · have hcost1 := initial.cost
    have hcost2 := eacc.cost
    rw [Finset.card_fin] at hcost2
    omega
  · rw [hsum]
    simpa using finalRep

end IPSToQuadraticTwoOccurrenceFactorCore.K2

-- K2Equivalence
noncomputable section
namespace IPSToQuadraticTwoOccurrenceFactorCore.K2

theorem k2_to_general : K2BooleanCorrectionExact→GeneralBooleanCorrectionExact := by
  apply uniform_from_lift; intro n v Q h x e d b ql eq size deg xd T z ready ax
  obtain ⟨U,g,keep,r⟩:=correction_pullback h Q ql eq x T d e b z xd ready deg ax
  refine ⟨U,g.trans (Nat.add_le_add_left ?_ _),keep,r⟩
  have gq : Q.gates.length≤e := by unfold dagEncodingBits at size; omega
  let c:=1+e*((e+1)*(2*e+3))+(e+2)
  have hc : 1+Q.gates.length*((e+1)*(2*e+3))+(e+2)≤c := by dsimp [c]; gcongr
  unfold pullNodes; change _≤(v+1)*(10+10*c+10*(n+1))
  calc _ ≤ v*c+v*(2*n) := Nat.add_le_add_right (Nat.mul_le_mul_left v hc) _
       _ = v*(c+2*n) := (Nat.mul_add ..).symm
       _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

end IPSToQuadraticTwoOccurrenceFactorCore.K2

theorem IPSToQuadraticTwoOccurrenceFactorCore.k2_p06_equivalence : IPSToQuadraticTwoOccurrenceFactorCore.K2GeneralEquivalence :=
  ⟨IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.shared_equivalence,
    IPSToQuadraticTwoOccurrenceFactorCore.GeneralCoreTransfer.general_to_k2,
    IPSToQuadraticTwoOccurrenceFactorCore.K2.k2_to_general⟩

theorem solution : IPSToQuadraticTwoOccurrenceFactorCore.K2GeneralEquivalence := IPSToQuadraticTwoOccurrenceFactorCore.k2_p06_equivalence

#print axioms solution
