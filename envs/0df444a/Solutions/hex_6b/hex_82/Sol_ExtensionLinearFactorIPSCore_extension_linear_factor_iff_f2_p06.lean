-- Prove2me | solution 1 for ExtensionLinearFactorIPSCore.extension_linear_factor_iff_f2_p06
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T16:03:45.579997+00:00
-- url     : https://prove2.me/submissions/87d5a54c-0312-484e-a051-09ce2cb160ed

import Definitions.hex_a7.hex_8a.Def_Def_ExtensionLinearFactorIPSCore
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
import Mathlib.Algebra.Field.ZMod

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
namespace ExtensionLinearFactorIPSCore.GeneralCoreTransfer
abbrev BGate := BooleanCorrectionIPSUniform.Gate
abbrev BDag := BooleanCorrectionIPSUniform.DAG

def gateTo {ι : Type*} : ExtensionLinearFactorIPSCore.F2Gate ι→BGate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j
def gateFrom {ι : Type*} : BGate ι→ExtensionLinearFactorIPSCore.F2Gate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j

def toBase {ι : Type*} (P : ExtensionLinearFactorIPSCore.F2DAG ι) : BDag ι := ⟨P.gates.map gateTo,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateTo,hg] at * <;> exact hh,by simpa using P.outputsValid⟩
def fromBase {ι : Type*} (P : BDag ι) : ExtensionLinearFactorIPSCore.F2DAG ι := ⟨P.gates.map gateFrom,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateFrom,hg] at * <;> exact hh,by simpa using P.outputsValid⟩

theorem poly_preserve {ι : Type*} (P : ExtensionLinearFactorIPSCore.F2DAG ι) (i : ℕ) : BooleanCorrectionIPSUniform.dagPoly (toBase P) i=ExtensionLinearFactorIPSCore.f2DagPoly P i := by
  have same (g : ExtensionLinearFactorIPSCore.F2Gate ι) (vs : List (MvPolynomial ι (ZMod 2))) : BooleanCorrectionIPSUniform.gateValue (fun j=>MvPolynomial.X j) vs (gateTo g)=ExtensionLinearFactorIPSCore.f2GateValue (fun j=>MvPolynomial.X j) vs g := by cases g <;> rfl
  change (((P.gates.map gateTo).foldl _ []).getD i 0)=_; simp only [List.foldl_map,same]; rfl

theorem cost_preserve {ι : Type*} [Fintype ι] (P : ExtensionLinearFactorIPSCore.F2DAG ι) (lab : ι→ℕ) : BooleanCorrectionIPSUniform.dagEncodingBits (toBase P) lab=ExtensionLinearFactorIPSCore.f2DagEncodingBits P lab := by
  unfold BooleanCorrectionIPSUniform.dagEncodingBits ExtensionLinearFactorIPSCore.f2DagEncodingBits; simp only [toBase,List.length_map,List.foldl_map]
  congr 2; congr 1; funext z g; cases g <;> rfl

theorem roundB {ι : Type*} (P : BDag ι) : toBase (fromBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem roundS {ι : Type*} (P : ExtensionLinearFactorIPSCore.F2DAG ι) : fromBase (toBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem from_poly {ι : Type*} (P : BDag ι) (i : ℕ) : ExtensionLinearFactorIPSCore.f2DagPoly (fromBase P) i=BooleanCorrectionIPSUniform.dagPoly P i := (poly_preserve _ _).symm.trans (by rw [roundB])
theorem from_cost {ι : Type*} [Fintype ι] (P : BDag ι) (lab : ι→ℕ) : ExtensionLinearFactorIPSCore.f2DagEncodingBits (fromBase P) lab=BooleanCorrectionIPSUniform.dagEncodingBits P lab := (cost_preserve _ _).symm.trans (by rw [roundB])
theorem outs {ι : Type*} (P : ExtensionLinearFactorIPSCore.F2DAG ι) : BooleanCorrectionIPSUniform.dagOutputsPoly (toBase P)=ExtensionLinearFactorIPSCore.f2DagOutputsPoly P := by
  change P.outputs.map (BooleanCorrectionIPSUniform.dagPoly (toBase P))=P.outputs.map (ExtensionLinearFactorIPSCore.f2DagPoly P); apply List.map_congr_left; intro i _; exact poly_preserve P i
theorem from_outs {ι : Type*} (P : BDag ι) : ExtensionLinearFactorIPSCore.f2DagOutputsPoly (fromBase P)=BooleanCorrectionIPSUniform.dagOutputsPoly P := (outs _).symm.trans (by rw [roundB])


theorem ips_iff : ExtensionLinearFactorIPSCore.UniformCNFIPS ↔ BooleanCorrectionIPSUniform.UniformCNFIPS := by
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

theorem correction_iff : ExtensionLinearFactorIPSCore.FixedF2P06 ↔ BooleanCorrectionIPSUniform.UniformBooleanCorrectionExact := by
  constructor
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (fromBase P) o ho (by rw [from_poly]; exact zero)
    refine ⟨toBase Q,len,?_,?_,?_⟩
    · change ExtensionLinearFactorIPSCore.f2DagPoly (fromBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(ExtensionLinearFactorIPSCore.f2DagOutputsPoly Q).getD i.val 0 at identity
      change BooleanCorrectionIPSUniform.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly (toBase Q)).getD i.val 0
      rw [outs]; rw [from_poly] at identity; exact identity
    · intro i; rw [outs]; simpa only [from_poly,from_cost] using deg i
    · rw [cost_preserve]; simpa only [from_poly,from_cost] using size
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (toBase P) o ho (by rw [poly_preserve]; exact zero)
    refine ⟨fromBase Q,len,?_,?_,?_⟩
    · change BooleanCorrectionIPSUniform.dagPoly (toBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 at identity
      change ExtensionLinearFactorIPSCore.f2DagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(ExtensionLinearFactorIPSCore.f2DagOutputsPoly (fromBase Q)).getD i.val 0; rw [from_outs]; rw [poly_preserve] at identity; exact identity
    · intro i; rw [from_outs]; simpa only [poly_preserve,cost_preserve] using deg i
    · rw [from_cost]; simpa only [poly_preserve,cost_preserve] using size

theorem shared_equivalence : ExtensionLinearFactorIPSCore.UniformCNFIPS ↔ ExtensionLinearFactorIPSCore.FixedF2P06 := ips_iff.trans (BooleanCorrectionIPSUniform.boolean_correction_iff_cnf_ips.trans correction_iff.symm)

end ExtensionLinearFactorIPSCore.GeneralCoreTransfer

-- ExtensionColorSemantics
noncomputable section
open Classical
namespace ExtensionLinearFactorIPSCore

theorem eval_mul {n : ℕ} (x : Fin n→F2) (p q : F4Poly n) : evalPair x (pmul p q)=f4Mul (evalPair x p) (evalPair x q) := by simp [evalPair,pmul,f4Mul]

theorem no_zero_divisors (x y : F4) : f4Mul x y=f4Zero ↔ x=f4Zero ∨ y=f4Zero := by
  obtain ⟨a,b⟩:=x; obtain ⟨c,d⟩:=y
  exact (show ∀a b c d : F2,f4Mul ⟨a,b⟩ ⟨c,d⟩=f4Zero ↔ (⟨a,b⟩ : F4)=f4Zero ∨ (⟨c,d⟩ : F4)=f4Zero by decide) a b c d

def MonoEdge {n : ℕ} (a : Fin n→Bool) (e : Edge n) : Prop := a e.1=a e.2.1 ∧ a e.2.1=a e.2.2

theorem factor_zero {n : ℕ} (a : Fin n→Bool) (e : Edge n) : evalPair (boolPoint a) (factor e)=f4Zero ↔ MonoEdge a e := by
  unfold MonoEdge factor; cases h : a e.1 <;> cases k : a e.2.1 <;> cases l : a e.2.2 <;> simp [evalPair,padd,pmul,pinput,boolPoint,f4Zero,h,k,l,CharTwo.add_self_eq_zero]

theorem product_zero_at {n : ℕ} (a : Fin n→Bool) (E : List (Edge n)) : evalPair (boolPoint a) (product E)=f4Zero ↔ ∃e∈E,MonoEdge a e := by
  have step (es : List (Edge n)) (p : F4Poly n) : evalPair (boolPoint a) (es.foldl (fun z e=>pmul z (factor e)) p)=f4Zero ↔ evalPair (boolPoint a) p=f4Zero ∨ ∃e∈es,MonoEdge a e := by
    induction es generalizing p with
    | nil => simp
    | cons e es ih => simp only [List.foldl_cons,ih,eval_mul,no_zero_divisors,factor_zero,List.mem_cons]; grind
  unfold product; rw [step]; simp [evalPair,pone,f4Zero]

theorem zero_iff_no_proper_coloring {n : ℕ} (E : List (Edge n)) : BooleanZero (product E) ↔ ¬∃a : Fin n→Bool,∀e∈E,¬MonoEdge a e := by
  unfold BooleanZero; simp_rw [product_zero_at]; push_neg; rfl

end ExtensionLinearFactorIPSCore

-- ExtensionNorm
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four
variable {n : ℕ}

def norm (p : F4Poly n) : Poly n := p.one^2+p.one*p.omega+p.omega^2

def nae (e : Edge n) : Poly n :=
  let a : Poly n := X e.1; let b : Poly n:=X e.2.1; let c : Poly n:=X e.2.2
  a+b+c+a*b+a*c+b*c

private theorem three_eq : (3 : Poly n)=1 := by rw [show (3:Poly n)=2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly n),zero_add]
private theorem five_eq : (5 : Poly n)=1 := by rw [show (5:Poly n)=2+3 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly n),zero_add,three_eq]

theorem norm_mul (p q : F4Poly n) : norm (pmul p q)=norm p*norm q := by
  dsimp [norm,pmul]; ring_nf <;> simp [three_eq,five_eq,CharTwo.two_eq_zero]

theorem norm_factor (e : Edge n) : norm (factor e)=nae e+(boolAxiom e.1+boolAxiom e.2.1+boolAxiom e.2.2) := by
  simp [norm,nae,factor,padd,pmul,pinput,boolAxiom]; ring_nf <;> simp [three_eq,CharTwo.two_eq_zero]

def naeProd (l : List (Edge n)) : Poly n := (l.map nae).prod

theorem norm_product (l : List (Edge n)) : norm (product l)=(l.map (fun e=>norm (factor e))).prod := by
  have walk (es : List (Edge n)) (p : F4Poly n) : norm (es.foldl (fun z e=>pmul z (factor e)) p)=norm p*(es.map (fun e=>norm (factor e))).prod := by
    induction es generalizing p with | nil=>simp | cons e es ih=>simp only [List.foldl_cons,ih,norm_mul,List.map_cons,List.prod_cons,mul_assoc]
  simpa [product,norm,pone] using walk l pone

def incid (e : Edge n) (i : Fin n) : Poly n := (if i=e.1 then 1 else 0)+(if i=e.2.1 then 1 else 0)+(if i=e.2.2 then 1 else 0)

def normCorrection : List (Edge n)→Fin n→Poly n
  | [],_=>0
  | e::l,i=>norm (factor e)*normCorrection l i+incid e i*naeProd l

theorem norm_correction (l : List (Edge n)) : norm (product l)=naeProd l+∑i:Fin n,boolAxiom i*normCorrection l i := by
  classical
  rw [norm_product]
  induction l with
  | nil=>simp [naeProd,normCorrection]
  | cons e l ih=>
    have edge : norm (factor e)=nae e+∑i:Fin n,boolAxiom i*incid e i := by simpa [incid,mul_add,mul_ite,Finset.sum_add_distrib] using norm_factor e
    have combine : norm (factor e)*naeProd l=nae e*naeProd l+(∑i:Fin n,boolAxiom i*incid e i)*naeProd l := by rw [edge,add_mul]
    simp only [List.map_cons,List.prod_cons,ih,normCorrection,mul_add,Finset.sum_add_distrib,show naeProd (e::l)=nae e*naeProd l from rfl]
    rw [combine,Finset.sum_mul,Finset.mul_sum]; simp_rw [←mul_assoc]; ring_nf

end ExtensionLinearFactorIPSCore.Four

-- F4DescentAlgebra
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four
variable {n : ℕ}

/-- The two coefficient streams in a common F₄ correction DAG. -/
def descentA (q : DAG n) (i : Fin n) : Poly n :=
  ((dagOutputs q).getD i.val pzero).one

def descentB (q : DAG n) (i : Fin n) : Poly n :=
  ((dagOutputs q).getD i.val pzero).omega

/-- Coefficients produced by taking the norm of a pair correction.  The arguments
`a` and `b` are the two coordinates being corrected. -/
def scalarCoefficient (q : DAG n) (a b : Poly n) (i : Fin n) : Poly n :=
  descentA q i * (a + b) + descentB q i * b

theorem norm_of_correction {q : DAG n} {a b : Poly n}
    (ha : a = ∑ i : Fin n, boolAxiom i * descentA q i)
    (hb : b = ∑ i : Fin n, boolAxiom i * descentB q i) :
    a^2 + a*b + b^2 = ∑ i : Fin n, boolAxiom i * scalarCoefficient q a b i := by
  have hs : (∑ i : Fin n, boolAxiom i * scalarCoefficient q a b i) =
      (∑ i : Fin n, boolAxiom i * descentA q i) * (a + b) +
        (∑ i : Fin n, boolAxiom i * descentB q i) * b := by
    simp only [scalarCoefficient, mul_add, Finset.sum_add_distrib]
    simp only [←mul_assoc,Finset.sum_mul]
  calc
    a^2 + a*b + b^2 =
        (∑ i : Fin n, boolAxiom i * descentA q i) * (a + b) +
          (∑ i : Fin n, boolAxiom i * descentB q i) * b := by
      rw [ha, hb]
      ring
    _ = ∑ i : Fin n, boolAxiom i * scalarCoefficient q a b i := hs.symm

theorem nae_product_correction (edges : List (Edge n)) (q : DAG n)
    (ha : (product edges).one = ∑ i : Fin n,
      boolAxiom i * descentA q i)
    (hb : (product edges).omega = ∑ i : Fin n,
      boolAxiom i * descentB q i) :
    naeProd edges = ∑ i : Fin n, boolAxiom i *
      (scalarCoefficient q (product edges).one (product edges).omega i +
        normCorrection edges i) := by
  have hn := norm_of_correction (q := q) ha hb
  have hc := norm_correction edges
  unfold norm at hc; rw [hn] at hc
  have hsub : naeProd edges =
      (∑ i : Fin n, boolAxiom i * scalarCoefficient q
        (product edges).one (product edges).omega i) +
      (∑ i : Fin n, boolAxiom i * normCorrection edges i) := by
    calc
      naeProd edges = (naeProd edges + ∑ i : Fin n,
          boolAxiom i * normCorrection edges i) +
          ∑ i : Fin n, boolAxiom i * normCorrection edges i := by
        simp [add_assoc, CharTwo.add_self_eq_zero]
      _ = _ := by rw [←hc]
  simpa only [mul_add,Finset.sum_add_distrib] using hsub

theorem uniform_f4_scalar_polynomial_correction
    (h : UniformF4LinearCorrection) (edges : List (Edge n))
    (hadm : Admissible edges) (hz : BooleanZero (product edges)) :
    ∃ q : DAG n, (dagOutputs q).length = n ∧
      naeProd edges = ∑ i : Fin n, boolAxiom i *
        (scalarCoefficient q (product edges).one (product edges).omega i +
          normCorrection edges i) := by
  obtain ⟨k, c, correct⟩ := h
  obtain ⟨q, ⟨ql, ha, hb⟩, _, _⟩ := correct n edges hadm hz
  exact ⟨q, by simpa [dagOutputs] using ql,
    nae_product_correction edges q ha hb⟩

end ExtensionLinearFactorIPSCore.Four

-- CoordinatesProduct
noncomputable section
namespace ExtensionLinearFactorIPSCore.Four
open MvPolynomial BooleanCorrectionIPSUniform BooleanCorrectionIPSUniform.Construction

abbrev BP (n : Nat) := MvPolynomial (Fin n) (ZMod 2)
def factorOne {n : Nat} (e : Edge n) : BP n := X e.1 + X e.2.2
def factorOmega {n : Nat} (e : Edge n) : BP n := X e.2.1 + X e.2.2

theorem factor_coordinates {n : Nat} (e : Edge n) :
    (factor e).one = factorOne e ∧ (factor e).omega = factorOmega e := by
  constructor <;> simp [factor, padd, pmul, pinput, factorOne, factorOmega, add_assoc, add_comm]

private abbrev BDag (n : Nat) := BooleanCorrectionIPSUniform.DAG (Fin n)
private def emptyDag (n : Nat) : BDag n := ⟨[], [], by simp, by simp⟩
private theorem addHas {n : Nat} {T : BDag n} {a b : BP n} (ha : Expr.Has T a) (hb : Expr.Has T b) : ∃ U, Expr.Ext T U 1 ∧ Expr.Has U (a+b) := add_nodes ha hb
private theorem mulHas {n : Nat} {T : BDag n} {a b : BP n} (ha : Expr.Has T a) (hb : Expr.Has T b) : ∃ U, Expr.Ext T U 1 ∧ Expr.Has U (a*b) := mul_nodes ha hb

private theorem multiply_edge {n : ℕ} (T : BDag n) (p : F4Poly n) (e : Edge n)
    (hp : Expr.Has T p.one) (hq : Expr.Has T p.omega) :
    ∃U,Expr.Ext T U 12 ∧ Expr.Has U (pmul p (factor e)).one ∧ Expr.Has U (pmul p (factor e)).omega := by
  obtain ⟨A,a,xa⟩:=Expr.emit T (.input e.1) trivial; change Expr.Has A (X e.1) at xa
  obtain ⟨B,b,xb⟩:=Expr.emit A (.input e.2.1) trivial; change Expr.Has B (X e.2.1) at xb
  obtain ⟨C,c,xc⟩:=Expr.emit B (.input e.2.2) trivial; change Expr.Has C (X e.2.2) at xc
  obtain ⟨D,d,u⟩:=addHas (c.keep (b.keep xa)) xc
  obtain ⟨E,h,v⟩:=addHas (d.keep (c.keep xb)) (d.keep xc)
  have all:=(((a.trans b).trans c).trans d).trans h
  obtain ⟨F,f,ac⟩:=mulHas (all.keep hp) (h.keep u)
  obtain ⟨G,g,bd⟩:=mulHas (f.keep (all.keep hq)) (f.keep v)
  obtain ⟨H,k,ad⟩:=mulHas (g.keep (f.keep (all.keep hp))) (g.keep (f.keep v))
  obtain ⟨I,i,bc⟩:=mulHas (k.keep (g.keep (f.keep (all.keep hq)))) (k.keep (g.keep (f.keep (h.keep u))))
  obtain ⟨J,j,lo⟩:=addHas (i.keep (k.keep (g.keep ac))) (i.keep (k.keep bd))
  obtain ⟨K,l,mid⟩:=addHas (j.keep (i.keep ad)) (j.keep bc)
  obtain ⟨L,m,hi⟩:=addHas mid (l.keep (j.keep (i.keep (k.keep bd))))
  have left:=((all.trans f).trans g).trans k
  have right:=((i.trans j).trans l).trans m
  refine ⟨L,left.trans right,?_,?_⟩
  · simpa only [pmul,(factor_coordinates e).1,(factor_coordinates e).2,factorOne,factorOmega] using m.keep (l.keep lo)
  · simpa only [pmul,(factor_coordinates e).1,(factor_coordinates e).2,factorOne,factorOmega] using hi

private theorem build {n : ℕ} (edges : List (Edge n)) :
    ∃ T : BDag n, Expr.Has T (product edges).one ∧ Expr.Has T (product edges).omega ∧ T.gates.length=2+12*edges.length := by
  have fold (es : List (Edge n)) (p : F4Poly n) (T : BDag n) (lo : Expr.Has T p.one) (hi : Expr.Has T p.omega) :
      ∃U,Expr.Ext T U (12*es.length) ∧
        Expr.Has U (es.foldl (fun z e=>pmul z (factor e)) p).one ∧ Expr.Has U (es.foldl (fun z e=>pmul z (factor e)) p).omega := by
    induction es generalizing T p with
    | nil=>exact ⟨T,⟨by simp,fun _ _=>rfl⟩,lo,hi⟩
    | cons e es ih=>
      obtain ⟨V,m,v,w⟩:=multiply_edge T p e lo hi
      obtain ⟨U,h,u,s⟩:=ih _ V v w
      exact ⟨U,by simpa [Nat.mul_succ,Nat.add_comm] using m.trans h,u,s⟩
  let O:=emptyDag n; obtain ⟨T,t,z⟩:=Expr.emit O .zero trivial
  obtain ⟨V,v,one⟩:=Expr.emit T .one trivial
  obtain ⟨U,h,p,q⟩:=fold edges pone V one (v.keep z)
  have size:=((t.trans v).trans h).length
  exact ⟨U,p,q,by simpa only [O,emptyDag,List.length_nil,zero_add] using size⟩

theorem product_coordinates (n : Nat) (edges : List (Edge n)) :
    ∃ T : BDag n, ∃ i∈T.outputs,∃ j∈T.outputs,
      BooleanCorrectionIPSUniform.dagPoly T i=(product edges).one ∧ BooleanCorrectionIPSUniform.dagPoly T j=(product edges).omega ∧
      T.gates.length=2+12*edges.length ∧ T.outputs.length=2 := by
  obtain ⟨T,⟨i,hi,pi⟩,⟨j,hj,pj⟩,size⟩:=build edges
  let U : BDag n:={T with outputs:=[i,j],outputsValid:=by intro k hk; simp at hk; rcases hk with rfl|rfl <;> assumption}
  exact ⟨U,i,by simp [U],j,by simp [U],pi,pj,size,rfl⟩

end ExtensionLinearFactorIPSCore.Four

-- CoordinateDescent
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four.Down
open BooleanCorrectionIPSUniform.Construction BooleanCorrectionIPSUniform.Construction.Expr
abbrev BD (n : ℕ):=BooleanCorrectionIPSUniform.DAG (Fin n)
variable {n : ℕ}
private def Pair (T : BD n) (v : F4Poly n):=Has T v.one ∧ Has T v.omega
private theorem plus {T : BD n} (x y : F4Poly n) (hx : Pair T x) (hy : Pair T y) : ∃U:BD n,U.gates.length≤T.gates.length+7 ∧ (∀z,Has T z→Has U z) ∧ Pair U (padd x y) := by
  obtain ⟨A,a,lo⟩:=add_nodes hx.1 hy.1; obtain ⟨U,b,hi⟩:=add_nodes (a.keep hx.2) (a.keep hy.2); exact ⟨U,by have:=a.length; have:=b.length; omega,fun _ h=>b.keep (a.keep h),b.keep lo,hi⟩
private theorem times {T : BD n} (x y : F4Poly n) (hx : Pair T x) (hy : Pair T y) : ∃U:BD n,U.gates.length≤T.gates.length+7 ∧ (∀z,Has T z→Has U z) ∧ Pair U (pmul x y) := by
  obtain ⟨A,a,ac⟩:=mul_nodes hx.1 hy.1; obtain ⟨B,b,bd⟩:=mul_nodes (a.keep hx.2) (a.keep hy.2)
  obtain ⟨C,c,ad⟩:=mul_nodes (b.keep (a.keep hx.1)) (b.keep (a.keep hy.2))
  obtain ⟨D,d,bc⟩:=mul_nodes (c.keep (b.keep (a.keep hx.2))) (c.keep (b.keep (a.keep hy.1)))
  obtain ⟨E,e,lo⟩:=add_nodes (d.keep (c.keep (b.keep ac))) (d.keep (c.keep bd))
  obtain ⟨F,f,mid⟩:=add_nodes (e.keep (d.keep ad)) (e.keep bc)
  obtain ⟨U,u,hi⟩:=add_nodes mid (f.keep (e.keep (d.keep (c.keep bd))))
  have ext:=(((((a.trans b).trans c).trans d).trans e).trans f).trans u
  exact ⟨U,ext.length.le,fun _ h=>ext.keep h,u.keep (f.keep lo),hi⟩

def Keep (T U : BD n) := ∀p,Has T p→Has U p
private theorem fold (gs : List (Gate n)) (vals : List (F4Poly n)) (T : BD n) (z : Has T 0) (one : Has T 1) (has : ∀v∈vals,Pair T v) :
    ∃U:BD n,U.gates.length≤T.gates.length+7*gs.length ∧ Keep T U ∧ ∀v∈gs.foldl (fun vs g=>vs++[gateValue vs g]) vals,Pair U v := by
  induction gs generalizing T vals with
  | nil=>exact ⟨T,by simp,fun _ h=>h,has⟩
  | cons g gs ih=>
    have arg (j : ℕ) : Pair T (vals.getD j pzero) := by by_cases h:j<vals.length; simp only [List.getD,List.getElem?_eq_getElem h,Option.getD_some]; exact has _ (List.getElem_mem h); simp only [List.getD,List.getElem?_eq_none (by omega : vals.length≤j),Option.getD_none]; exact ⟨z,z⟩
    have constant (c:F2) : Has T (C c) := by rcases (show ∀u:F2,u=0 ∨ u=1 by decide) c with rfl|rfl <;> simp [z,one]
    have step : ∃A:BD n,A.gates.length≤T.gates.length+7 ∧ Keep T A ∧ Pair A (gateValue vals g) := by
      cases g with
      | input i=>obtain ⟨A,e,h⟩:=emit T (.input i) trivial; exact ⟨A,by have:=e.length; omega,fun _ h=>e.keep h,h,e.keep z⟩
      | zero=>exact ⟨T,by omega,fun _ h=>h,z,z⟩
      | one=>exact ⟨T,by omega,fun _ h=>h,one,z⟩
      | constant c=>exact ⟨T,by omega,fun _ h=>h,constant _,constant _⟩
      | add a b=>exact plus _ _ (arg a) (arg b)
      | mul a b=>exact times _ _ (arg a) (arg b)
    obtain ⟨A,c,keep,v⟩:=step
    obtain ⟨U,cu,ku,all⟩:=ih (vals++[gateValue vals g]) A (keep _ z) (keep _ one) (by intro p h; rcases List.mem_append.mp h with h|h; exact ⟨keep _ (has p h).1,keep _ (has p h).2⟩; simpa using (List.mem_singleton.mp h).symm ▸ v)
    exact ⟨U,by simp only [List.length_cons,Nat.mul_succ]; omega,fun p h=>ku p (keep p h),all⟩

theorem compile (Q : DAG n) (ql : (dagOutputs Q).length=n) (T : BD n) (z : Has T 0) (one : Has T 1) :
    ∃U : BD n,U.gates.length≤T.gates.length+7*Q.gates.length ∧ Keep T U ∧ ∀i:Fin n,Has U (descentA Q i) ∧ Has U (descentB Q i) := by
  obtain ⟨U,c,keep,h⟩:=fold Q.gates [] T z one (by simp)
  have go (j : ℕ) : Pair U (dagPoly Q j) := by
    by_cases hj:j<(dagValues Q).length
    · simp only [dagPoly,List.getD,List.getElem?_eq_getElem hj,Option.getD_some]; exact h _ (List.getElem_mem hj)
    · simp only [dagPoly,List.getD,List.getElem?_eq_none (by omega : (dagValues Q).length≤j),Option.getD_none]; exact ⟨keep _ z,keep _ z⟩
  refine ⟨U,c,keep,?_⟩; intro i
  have mem : i.val<Q.outputs.length := by simpa [dagOutputs] using (i.isLt.trans_le ql.ge)
  have ix : (dagOutputs Q).getD i.val pzero=dagPoly Q Q.outputs[i.val] := by simp [dagOutputs,List.getD,List.getElem?_eq_getElem mem]
  change Pair U ((dagOutputs Q).getD i.val pzero); rw [ix]; apply go

end ExtensionLinearFactorIPSCore.Four.Down

-- NormCoefficients
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four.Down
open BooleanCorrectionIPSUniform.Construction BooleanCorrectionIPSUniform.Construction.Expr
variable {n : ℕ}

theorem vector {I : Type*} [Fintype I] (T : BD n) (cost : ℕ) (v : I→Poly n) (make : ∀i,∀A:BD n,Keep T A→∃B:BD n,B.gates.length≤A.gates.length+cost ∧ Keep A B ∧ Has B (v i)) : ∃U:BD n,U.gates.length≤T.gates.length+Fintype.card I*cost ∧ Keep T U ∧ ∀i,Has U (v i) := by
  classical
  have go (s : Finset I) : ∃U:BD n,U.gates.length≤T.gates.length+s.card*cost ∧ Keep T U ∧ ∀i∈s,Has U (v i) := by
    induction s using Finset.induction_on with
    | empty=>exact ⟨T,by simp,fun _ h=>h,by simp⟩
    | @insert i s no ih=>
      obtain ⟨A,ac,ak,ah⟩:=ih; obtain ⟨B,bc,bk,bh⟩:=make i A ak
      refine ⟨B,?_,fun p h=>bk p (ak p h),?_⟩
      · rw [Finset.card_insert_of_notMem no,Nat.succ_mul]; omega
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl|h; exact bh; exact bk _ (ah j h)
  obtain ⟨U,l,k,all⟩:=go Finset.univ; exact ⟨U,by simpa using l,k,fun j=>all j (Finset.mem_univ _)⟩

def naeE (e : Edge n) : Expr (Fin n) := let a:=Expr.input e.1; let b:=Expr.input e.2.1; let c:=Expr.input e.2.2; .add (.add (.add (.add (.add a b) c) (.mul a b)) (.mul a c)) (.mul b c)
def axE (i : Fin n) : Expr (Fin n) := .add (.mul (.input i) (.input i)) (.input i)
def normE (e : Edge n) : Expr (Fin n) := .add (naeE e) (.add (.add (axE e.1) (axE e.2.1)) (axE e.2.2))
private theorem normE_eq (e : Edge n) : (normE e).poly=norm (factor e) := (norm_factor e).symm
private theorem bit_inc (e : Edge n) (i : Fin n) : incid e i=0 ∨ incid e i=1 := by
  unfold incid; split <;> split <;> split <;> simp [CharTwo.add_self_eq_zero]

theorem norm_table (l : List (Edge n)) (T : BD n) (z : Has T 0) (one : Has T 1) :
    ∃U:BD n,U.gates.length≤T.gates.length+l.length*(53+n*3) ∧ Keep T U ∧ Has U (naeProd l) ∧ ∀i,Has U (normCorrection l i) := by
  induction l with
  | nil=>exact ⟨T,by simp,fun _ h=>h,one,fun _=>z⟩
  | cons e l ih=>
    obtain ⟨A,ac,ka,hp,nc⟩:=ih
    obtain ⟨B,b,raw⟩:=compile_into (naeE e) A; change Has B (nae e) at raw
    obtain ⟨C,c,nm⟩:=compile_into (normE e) B; rw [normE_eq] at nm
    obtain ⟨D,d,prod⟩:=mul_nodes (c.keep raw) (c.keep (b.keep hp))
    let kA : Keep A D:=fun _ h=>d.keep (c.keep (b.keep h))
    obtain ⟨U,ul,ku,all⟩:=vector D 3 (normCorrection (e::l)) (by
      intro i Y ky
      have ci : Has Y (incid e i) := by rcases bit_inc e i with h|h <;> rw [h]; exact ky _ (kA _ (ka _ z)); exact ky _ (kA _ (ka _ one))
      obtain ⟨A',a',h1⟩:=mul_nodes (ky _ (d.keep nm)) (ky _ (kA _ (nc i)))
      obtain ⟨B',b',h2⟩:=mul_nodes (a'.keep ci) (a'.keep (ky _ (kA _ hp)))
      obtain ⟨U,u,h3⟩:=add_nodes (b'.keep h1) h2; have ext:=(a'.trans b').trans u
      exact ⟨U,ext.length.le,fun _ h=>ext.keep h,h3⟩)
    refine ⟨U,?_,fun p h=>ku p (kA p (ka p h)),ku _ prod,all⟩
    have bl : B.gates.length=A.gates.length+17:=b.length
    have cl : C.gates.length=B.gates.length+35:=c.length; have dl:=d.length; rw [Fintype.card_fin] at ul
    have count : (e::l).length*(53+n*3)=l.length*(53+n*3)+(53+n*3):=Nat.succ_mul ..; omega

private theorem sumDeg {x y : Poly n} {d : ℕ} (h : x.totalDegree≤d) (k : y.totalDegree≤d) : (x+y).totalDegree≤d := (totalDegree_add _ _).trans (max_le h k)
private theorem X2 (i : Fin n) : (X i:Poly n).totalDegree≤2 := by simp
private theorem XX (i j : Fin n) : ((X i:Poly n)*X j).totalDegree≤2 := (totalDegree_mul _ _).trans (by simp)
private theorem edeg (e : Edge n) : (nae e).totalDegree≤2 ∧ (norm (factor e)).totalDegree≤2 := by
  have a (i : Fin n) : (boolAxiom i).totalDegree≤2 := sumDeg (XX ..) (X2 _)
  have h : (nae e).totalDegree≤2 := sumDeg (sumDeg (sumDeg (sumDeg (sumDeg (X2 _) (X2 _)) (X2 _)) (XX ..)) (XX ..)) (XX ..)
  exact ⟨h,by rw [norm_factor]; exact sumDeg h (sumDeg (sumDeg (a _) (a _)) (a _))⟩

theorem norm_degs (l : List (Edge n)) : (naeProd l).totalDegree≤2*l.length ∧ ∀i,(normCorrection l i).totalDegree≤2*l.length := by
  induction l with
  | nil=>simp [naeProd,normCorrection]
  | cons e l ih=>
    let D:=2*l.length; have count : 2*(e::l).length=2+D := by dsimp [D]; simp [Nat.mul_succ,Nat.add_comm]
    rw [count]; refine ⟨(totalDegree_mul ..).trans (Nat.add_le_add (edeg e).1 ih.1),?_⟩; intro i
    have ci : (incid e i).totalDegree≤2 := by rcases bit_inc e i with eq|eq <;> simp [eq]
    exact sumDeg ((totalDegree_mul ..).trans (Nat.add_le_add (edeg e).2 (ih.2 i))) ((totalDegree_mul ..).trans (Nat.add_le_add ci ih.1))

theorem product_deg (l : List (Edge n)) : pdegree (product l)≤l.length := by
  have step (e : Edge n) (p : F4Poly n) : pdegree (pmul p (factor e))≤pdegree p+1 := by
    have a : (factor e).one.totalDegree≤1 := by rw [(factor_coordinates e).1]; exact sumDeg (by simp) (by simp)
    have b : (factor e).omega.totalDegree≤1 := by rw [(factor_coordinates e).2]; exact sumDeg (by simp) (by simp)
    have u : p.one.totalDegree≤pdegree p := le_max_left ..; have v : p.omega.totalDegree≤pdegree p := le_max_right ..
    exact max_le (sumDeg ((totalDegree_mul ..).trans (Nat.add_le_add u a)) ((totalDegree_mul ..).trans (Nat.add_le_add v b))) (sumDeg (sumDeg ((totalDegree_mul ..).trans (Nat.add_le_add u b)) ((totalDegree_mul ..).trans (Nat.add_le_add v a))) ((totalDegree_mul ..).trans (Nat.add_le_add v b)))
  have go (es : List (Edge n)) (p : F4Poly n) : pdegree (es.foldl (fun p e=>pmul p (factor e)) p)≤pdegree p+es.length := by
    induction es generalizing p with
    | nil=>simp
    | cons e es ih=>apply (ih _).trans; simp only [List.length_cons]; have:=step e p; omega
  simpa [product,pdegree,pone] using go l pone

end ExtensionLinearFactorIPSCore.Four.Down

-- RegularBaseArtifact
namespace RegularPositiveNAECore

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

def edgeVars {n m : Nat} (edge : Fin m → Fin 3 → Fin n) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.image (edge e)

/-- Explicit ordering is only a presentation: repeated permutations do not
count as distinct edges. -/
structure R4Instance (n m : Nat) where
  positiveVertices : 0 < n
  positiveEdges : 0 < m
  edge : Fin m → Fin 3 → Fin n
  edgeInjective : ∀ e, Function.Injective (edge e)
  edgeSetInjective : ∀ e f, edgeVars edge e = edgeVars edge f → e = f
  linear : ∀ e f, e ≠ f →
    (edgeVars edge e ∩ edgeVars edge f).card ≤ 1
  fourRegular : ∀ v : Fin n,
    (Finset.univ.filter fun e : Fin m => v ∈ edgeVars edge e).card = 4
  connected : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ u ∈ S, ∃ v ∉ S, ∃ e : Fin m,
      u ∈ edgeVars edge e ∧ v ∈ edgeVars edge e

def naeFactor {n : Nat} (a b c : Fin n) : Poly (Fin n) :=
  MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c +
    MvPolynomial.X a * MvPolynomial.X b +
    MvPolynomial.X a * MvPolynomial.X c +
    MvPolynomial.X b * MvPolynomial.X c

def regularNAEProduct {n m : Nat} (H : R4Instance n m) : Poly (Fin n) :=
  ∏ e : Fin m, naeFactor (H.edge e 0) (H.edge e 1) (H.edge e 2)

def boolPoint {n : Nat} (a : Fin n → Bool) : Fin n → F2 :=
  fun i => if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

/-- Number of bits for the explicit vertex/edge records; each endpoint label
is charged its binary length, including a delimiter bit. -/
def instanceEncodingBits (n m : Nat) : Nat :=
  n + m + 3 * m * (Nat.log2 (n + 1) + 1)

/-- Topologically ordered shared arithmetic circuit with formal semantics. -/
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
  c.gates.foldl (fun values gate => values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : DAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagOutputsPoly {ι : Type*} (c : DAG ι) : List (Poly ι) :=
  c.outputs.map (dagPoly c)

/-- Label-aware bit size of the circuit encoding. References and output indices
are charged in unary, so the measure is explicit and at least the gate count. -/
def dagEncodingBits {ι : Type*} (c : DAG ι) (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0 +
    c.outputs.foldl (fun z o => z + o + 1) 0

def boolAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))
abbrev IPSVar (n m : Nat) := Fin n ⊕ (Fin m ⊕ Fin n)

def literalFalsity {n : Nat} (l : Literal n) : Poly (Fin n) :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) : Poly (Fin n) :=
  ∏ l ∈ clause, literalFalsity l

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clausePolynomial (φ.get j)

def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (boolPoint a) (cnfPolynomial φ j) = 1

def cnfEncodingBits {n : Nat} (φ : CNF n) : Nat :=
  n + φ.length + φ.foldl (fun z clause => z + 1 +
    clause.toList.foldl (fun w l => w + l.1.val + 2) 0) 0

def ipsZeroSubstitution {n m : Nat} : IPSVar n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def ipsGeneratorSubstitution {n : Nat} (φ : CNF n) :
    IPSVar n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfPolynomial φ j
  | Sum.inr (Sum.inr i) => boolAxiom i

/-- Both identities are substitutions of the same selected output wire. -/
def circuitIPSCertificate {n : Nat} (φ : CNF n)
    (c : DAG (IPSVar n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length))
      (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (ipsGeneratorSubstitution φ) (dagPoly c o) = 1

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

def CorrectionIdentity {n : Nat} (P : Poly (Fin n)) (Q : DAG (Fin n)) : Prop :=
  P = ∑ i : Fin n, boolAxiom i * (dagOutputsPoly Q).getD i.val 0

/-- Uniform correction for the all-positive NAE factor class. The constants
are independent of n, m, H, and the particular Boolean-zero product. -/
def UniformRegularNAECorrection : Prop :=
  ∃ k c₀ : Nat, ∀ (n m : Nat) (H : R4Instance n m),
    BooleanZero (regularNAEProduct H) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (regularNAEProduct H) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (instanceEncodingBits n m +
            (regularNAEProduct H).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (instanceEncodingBits n m +
          (regularNAEProduct H).totalDegree + 1) ^ k * c₀

def UniformBooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (P : DAG (Fin n)) (o : Nat),
    o ∈ P.outputs →
    (∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) (dagPoly P o) = 0) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (dagPoly P o) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀

def RegularPositiveNAEFactorCore : Prop :=
  (UniformCNFIPS ↔ UniformBooleanCorrectionExact) ∧
    (UniformBooleanCorrectionExact ↔ UniformRegularNAECorrection)

end
end RegularPositiveNAECore

noncomputable section
namespace RegularPositiveNAECore.GeneralCoreTransfer
abbrev BGate := BooleanCorrectionIPSUniform.Gate
abbrev BDag := BooleanCorrectionIPSUniform.DAG

def gateTo {ι : Type*} : RegularPositiveNAECore.Gate ι→BGate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j
def gateFrom {ι : Type*} : BGate ι→RegularPositiveNAECore.Gate ι
  | .input i=>.input i | .zero=>.zero | .one=>.one | .add i j=>.add i j | .mul i j=>.mul i j

def toBase {ι : Type*} (P : RegularPositiveNAECore.DAG ι) : BDag ι := ⟨P.gates.map gateTo,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateTo,hg] at * <;> exact hh,by simpa using P.outputsValid⟩
def fromBase {ι : Type*} (P : BDag ι) : RegularPositiveNAECore.DAG ι := ⟨P.gates.map gateFrom,P.outputs,by
  intro i hi
  have h : i<P.gates.length := by simpa using hi
  have hh:=P.referencesEarlier i h; rw [List.getElem?_map,List.getElem?_eq_getElem h]; rw [List.getElem?_eq_getElem h] at hh
  cases hg:P.gates[i] <;> simp [gateFrom,hg] at * <;> exact hh,by simpa using P.outputsValid⟩

theorem poly_preserve {ι : Type*} (P : RegularPositiveNAECore.DAG ι) (i : ℕ) : BooleanCorrectionIPSUniform.dagPoly (toBase P) i=RegularPositiveNAECore.dagPoly P i := by
  have same (g : RegularPositiveNAECore.Gate ι) (vs : List (MvPolynomial ι (ZMod 2))) : BooleanCorrectionIPSUniform.gateValue (fun j=>MvPolynomial.X j) vs (gateTo g)=RegularPositiveNAECore.gateValue (fun j=>MvPolynomial.X j) vs g := by cases g <;> rfl
  change (((P.gates.map gateTo).foldl _ []).getD i 0)=_; simp only [List.foldl_map,same]; rfl

theorem cost_preserve {ι : Type*} [Fintype ι] (P : RegularPositiveNAECore.DAG ι) (lab : ι→ℕ) : BooleanCorrectionIPSUniform.dagEncodingBits (toBase P) lab=RegularPositiveNAECore.dagEncodingBits P lab := by
  unfold BooleanCorrectionIPSUniform.dagEncodingBits RegularPositiveNAECore.dagEncodingBits; simp only [toBase,List.length_map,List.foldl_map]
  congr 2; congr 1; funext z g; cases g <;> rfl

theorem roundB {ι : Type*} (P : BDag ι) : toBase (fromBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem roundS {ι : Type*} (P : RegularPositiveNAECore.DAG ι) : fromBase (toBase P)=P := by
  cases P with | mk gs os topo out => simp only [toBase,fromBase,List.map_map]; congr 1; apply List.map_congr_left ?_ |>.trans (List.map_id _); intro g _; cases g <;> rfl

theorem from_poly {ι : Type*} (P : BDag ι) (i : ℕ) : RegularPositiveNAECore.dagPoly (fromBase P) i=BooleanCorrectionIPSUniform.dagPoly P i := (poly_preserve _ _).symm.trans (by rw [roundB])
theorem from_cost {ι : Type*} [Fintype ι] (P : BDag ι) (lab : ι→ℕ) : RegularPositiveNAECore.dagEncodingBits (fromBase P) lab=BooleanCorrectionIPSUniform.dagEncodingBits P lab := (cost_preserve _ _).symm.trans (by rw [roundB])
theorem outs {ι : Type*} (P : RegularPositiveNAECore.DAG ι) : BooleanCorrectionIPSUniform.dagOutputsPoly (toBase P)=RegularPositiveNAECore.dagOutputsPoly P := by
  change P.outputs.map (BooleanCorrectionIPSUniform.dagPoly (toBase P))=P.outputs.map (RegularPositiveNAECore.dagPoly P); apply List.map_congr_left; intro i _; exact poly_preserve P i
theorem from_outs {ι : Type*} (P : BDag ι) : RegularPositiveNAECore.dagOutputsPoly (fromBase P)=BooleanCorrectionIPSUniform.dagOutputsPoly P := (outs _).symm.trans (by rw [roundB])


theorem ips_iff : RegularPositiveNAECore.UniformCNFIPS ↔ BooleanCorrectionIPSUniform.UniformCNFIPS := by
  constructor
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n φ hu; obtain ⟨T,o,⟨mem,zero,one⟩,deg,enc⟩:=h n φ hu
    refine ⟨toBase T,o,⟨mem,?_,?_⟩,?_,?_⟩
    · rw [poly_preserve]; exact zero
    · rw [poly_preserve]; exact one
    · rw [poly_preserve]; exact deg
    · rw [cost_preserve]; exact enc
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n φ hu; obtain ⟨T,o,cert,deg,enc⟩:=h n φ hu
    refine ⟨fromBase T,o,⟨cert.1,?_,?_⟩,?_,?_⟩
    · rw [from_poly]; exact cert.2.1
    · rw [from_poly]; exact cert.2.2
    · rw [from_poly]; exact deg
    · rw [from_cost]; exact enc

theorem correction_iff : RegularPositiveNAECore.UniformBooleanCorrectionExact ↔ BooleanCorrectionIPSUniform.UniformBooleanCorrectionExact := by
  constructor
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (fromBase P) o ho (by rw [from_poly]; exact zero)
    refine ⟨toBase Q,len,?_,?_,?_⟩
    · change RegularPositiveNAECore.dagPoly (fromBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(RegularPositiveNAECore.dagOutputsPoly Q).getD i.val 0 at identity
      change BooleanCorrectionIPSUniform.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly (toBase Q)).getD i.val 0
      rw [outs]; rw [from_poly] at identity; exact identity
    · intro i; rw [outs]; simpa only [from_poly,from_cost] using deg i
    · rw [cost_preserve]; simpa only [from_poly,from_cost] using size
  · rintro ⟨k,c,h⟩; refine ⟨k,c,?_⟩; intro n P o ho zero
    obtain ⟨Q,len,identity,deg,size⟩:=h n (toBase P) o ho (by rw [poly_preserve]; exact zero)
    refine ⟨fromBase Q,len,?_,?_,?_⟩
    · change BooleanCorrectionIPSUniform.dagPoly (toBase P) o=∑i:Fin n,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 at identity
      change RegularPositiveNAECore.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(RegularPositiveNAECore.dagOutputsPoly (fromBase Q)).getD i.val 0; rw [from_outs]; rw [poly_preserve] at identity; exact identity
    · intro i; rw [from_outs]; simpa only [poly_preserve,cost_preserve] using deg i
    · rw [from_cost]; simpa only [poly_preserve,cost_preserve] using size

theorem shared_equivalence : RegularPositiveNAECore.UniformCNFIPS ↔ RegularPositiveNAECore.UniformBooleanCorrectionExact := ips_iff.trans (BooleanCorrectionIPSUniform.boolean_correction_iff_cnf_ips.trans correction_iff.symm)

end RegularPositiveNAECore.GeneralCoreTransfer

-- RegularGadgets
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget

/-- Deleting the terminal line of the Fano plane leaves six constraints. -/
def fano : Fin 6→Fin 3→Fin 7 := ![![0,3,4],![0,5,6],![1,3,5],![1,4,6],![2,3,6],![2,4,5]]
def ends {V : Type*} [DecidableEq V] (s : Fin 3→V) : Finset V := Finset.univ.image s

def proper {V : Type*} (a : V→Bool) (s : Fin 3→V) : Prop := ¬(a (s 0)=a (s 1) ∧ a (s 1)=a (s 2))
instance {V : Type*} (a : V→Bool) (s : Fin 3→V) : Decidable (proper a s) := inferInstanceAs (Decidable (¬(_=_ ∧ _=_)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem fano_forces : ∀a:Fin 7→Bool,(∀e,proper a (fano e)) → a 0=a 1 ∧ a 1=a 2 := by decide

def fanoFill (t : Bool) (i : Fin 7) : Bool := if i.val<3 then t else !t
theorem fano_extends : ∀t:Bool,∀e,proper (fanoFill t) (fano e) := by decide
theorem fano_ports : ∀e:Fin 6,∀i:Fin 3,(fano e i).val<3 ↔ i=0 := by decide
theorem fano_inj : ∀e,Function.Injective (fano e) := by decide
theorem fano_linear : ∀e f:Fin 6,e≠f→(ends (fano e)∩ends (fano f)).card≤1 := by decide
theorem fano_degrees : ∀v:Fin 7,(Finset.univ.filter (fun e=>v∈ends (fano e))).card=(if v.val<3 then 2 else 3) := by decide

def naeVal {R : Type*} [CommSemiring R] (a b c : R) := a+b+c+a*b+a*c+b*c

theorem fano_poly {n : ℕ} (t : Poly (Fin n)) : naeVal t (1+t) (1+t)=1+(t^2+t) := by
  have h3 : (3:Poly (Fin n))=1 := by rw [show (3:Poly (Fin n))=2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),zero_add]
  have h7 : (7:Poly (Fin n))=1 := by rw [show (7:Poly (Fin n))=3*2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),mul_zero,zero_add]
  dsimp [naeVal]; ring_nf <;> simp [h3,h7]
theorem complement_poly {n : ℕ} (x y z : Poly (Fin n)) : naeVal (1+x) (1+y) (1+z)=naeVal x y z := by
  dsimp [naeVal]; ring_nf <;> simp [show (3:Poly (Fin n))=1 by rw [show (3:Poly (Fin n))=2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),zero_add],show (6:Poly (Fin n))=0 by rw [show (6:Poly (Fin n))=3*2 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),mul_zero]]

abbrev Copy := Fin 3 × Fin 5
private def shift (i : Fin 4) : Fin 5 := i.castLE (by decide)
def triple (i : Fin 4) (t : Fin 5) : Fin 3→Copy := ![(0,t),(1,t+shift i),(2,t+2*shift i)]
def band (i : Fin 4) (t : Fin 5) := ends (triple i t)

theorem band_three : ∀i t,(band i t).card=3 := by decide
theorem band_linear : ∀i j t u,(i,t)≠(j,u)→(band i t∩band j u).card≤1 := by decide
theorem band_incidence : ∀v:Copy,∀i:Fin 4,(Finset.univ.filter (fun t=>v∈band i t)).card=1 := by decide
def flip (v : Copy) := decide (v.1=1)
theorem band_twocolor : ∀b:Bool,∀i t,proper (fun x=>b ^^ flip x) (triple i t) := by decide

/-- The first two classes already connect all fifteen copies. -/
theorem band_connected (A : Copy→Prop) (start : A (0,0))
    (closed : ∀i : Fin 4,i.val<2→∀t:Fin 5,∀v∈band i t,∀w∈band i t,A v→A w) : ∀u,A u := by
  have zero (h : Fin 3) (t : Fin 5) : (h,t)∈band 0 t := by fin_cases h <;> simp [band,ends,triple,shift,Fin.exists_fin_succ]
  have first (t : Fin 5) (h : A (0,t)) : A (0,t+1) := by
    have l : (0,t)∈band 1 t := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    have r : (1,t+1)∈band 1 t := Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    exact closed 0 (by decide) (t+1) _ (zero 1 _) _ (zero 0 _) (closed 1 (by decide) t _ l _ r h)
  have root (t : Fin 5) : A (0,t) := by fin_cases t <;> first | exact start | exact first 0 start | exact first 1 (first 0 start) | exact first 2 (first 1 (first 0 start)) | exact first 3 (first 2 (first 1 (first 0 start)))
  rintro ⟨h,t⟩; exact closed 0 (by decide) t _ (zero 0 t) _ (zero h t) (root t)

end RegularPositiveNAECore.Gadget

-- NAEBusIndex
noncomputable section
namespace RegularPositiveNAECore.Gadget.Bus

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

end RegularPositiveNAECore.Gadget.Bus

-- RegularCompletion
noncomputable section
namespace RegularPositiveNAECore.Gadget
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def degree {α β : Type*} [Fintype β] [DecidableEq α] (edge : β→Fin 3→α) (v : α) := (Finset.univ.filter (fun b=>v∈ends (edge b))).card
def conn {α β : Type*} (edge : β→Fin 3→α) : Prop :=
  ∀A:α→Prop,(∃x,A x) → (∀e i j,A (edge e i)→A (edge e j)) → ∀x,A x

def pairUnique {α β : Type*} (edge : β→Fin 3→α) : Prop :=
  ∀e f a b c d,edge e a=edge f c → edge e b=edge f d → a≠b → e=f

structure Loose (V E : Type*) [Fintype E] [DecidableEq V] where
  edge : E→Fin 3→V
  inject : ∀e,Function.Injective (edge e)
  pair : pairUnique edge
  bounded : ∀v, degree edge v≤4
  bridge : ∃v, degree edge v≤2
  connected : conn edge

abbrev Vertex (V : Type*) := Copy×V
abbrev Edges (H : Loose V E) := (Copy×E) ⊕ (Σv:V,Fin (4-degree H.edge v)×Fin 5)
def cls {m : ℕ} (i : Fin (4-m)) : Fin 4 := ⟨i.val,by have:=i.isLt; omega⟩
def reg (H : Loose V E) : Edges H→Fin 3→Vertex V
  | .inl (c,e),i=>(c,H.edge e i)
  | .inr ⟨v,(k,t)⟩,i=>(triple (cls k) t i,v)

private theorem triple_inj : ∀k t,Function.Injective (triple k t) := by decide
private theorem triple_pair (k l : Fin 4) (t u : Fin 5) (a b c d : Fin 3) (h : triple k t a=triple l u c) (i : triple k t b=triple l u d) (ab : a≠b) : (k,t)=(l,u) := by
  by_contra neq; have one:=Finset.card_le_one.mp (band_linear k l t u neq)
  have mem (k : Fin 4) (t : Fin 5) (i : Fin 3) : triple k t i∈band k t := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ab (triple_inj k t (one _ (Finset.mem_inter.mpr ⟨mem _ _ _,h ▸ mem _ _ c⟩) _ (Finset.mem_inter.mpr ⟨mem _ _ _,i ▸ mem _ _ d⟩)))

theorem reg_inj (H : Loose V E) (r : Edges H) : Function.Injective (reg H r) := by
  rcases r with ⟨c,e⟩|⟨v,k,t⟩
  · intro a b eq; exact H.inject e (congrArg Prod.snd eq)
  · intro a b eq; exact triple_inj _ _ (congrArg Prod.fst eq)

theorem reg_pair (H : Loose V E) : pairUnique (reg H) := by
  intro e f a b c d h i ab
  rcases e with ⟨u,e⟩|⟨v,k,t⟩ <;> rcases f with ⟨u',f⟩|⟨v',l,t'⟩
  · have cu : u=u' := congrArg Prod.fst h; have ef:=H.pair _ _ _ _ _ _ (congrArg Prod.snd h) (congrArg Prod.snd i) ab; rw [cu,ef]
  · have ha : H.edge e a=v' := congrArg Prod.snd h; have hb : H.edge e b=v' := congrArg Prod.snd i; exact False.elim (ab (H.inject e (ha.trans hb.symm)))
  · have ha : triple (cls k) t a=u' := congrArg Prod.fst h; have hb : triple (cls k) t b=u' := congrArg Prod.fst i; exact False.elim (ab (triple_inj _ _ (ha.trans hb.symm)))
  · have vv : v=v' := congrArg Prod.snd h; subst v'
    have id:=triple_pair (cls k) (cls l) t t' a b c d (congrArg Prod.fst h) (congrArg Prod.fst i) ab
    have kl : k=l := Fin.ext (congrArg (fun p : Fin 4×Fin 5=>p.1.val) id); have tt:=congrArg Prod.snd id; simp only [Prod.snd] at tt; rw [kl,tt]

private theorem hor (H : Loose V E) (c u : Copy) (e : E) (v : V) :
    (c,v)∈ends (reg H (.inl (u,e))) ↔ u=c ∧ v∈ends (H.edge e) := by
  simp only [ends,Finset.mem_image,Finset.mem_univ,true_and,reg,Prod.mk.injEq]; grind
private theorem vert (H : Loose V E) (c : Copy) (v w : V) (j : Fin (4-degree H.edge w)) (t : Fin 5) :
    (c,v)∈ends (reg H (.inr ⟨w,j,t⟩)) ↔ w=v ∧ c∈band (cls j) t := by
  simp only [band,ends,Finset.mem_image,Finset.mem_univ,true_and,reg,Prod.mk.injEq]; grind

private theorem sumdegree {α β : Type*} [Fintype β] [DecidableEq α] (edge : β→Fin 3→α) (v : α) : degree edge v=∑b:β,if v∈ends (edge b) then 1 else 0 := by classical simp [degree]

theorem reg_degree (H : Loose V E) (c : Copy) (v : V) : degree (reg H) (c,v)=4 := by
  classical
  have row (w) (j : Fin (4-degree H.edge w)) : (∑t:Fin 5, if c∈band (cls j) t then 1 else 0 : ℕ)=1 := by simpa using band_incidence c (cls j)
  rw [sumdegree,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type,hor,vert,ite_and]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [←sumdegree]; rcases c with ⟨h,t⟩; simp [Prod.mk.injEq,ite_and,Finset.sum_ite_irrel]; have := H.bounded v; omega

theorem reg_conn (H : Loose V E) : conn (reg H) := by
  intro A hA closed; obtain ⟨⟨c,x⟩,hx⟩:=hA; obtain ⟨v,dv⟩:=H.bridge
  let B (c : Copy):=∀y,A (c,y)
  have spread (t : Copy) (w : V) (h : A (t,w)) : B t := H.connected (fun z=>A (t,z)) ⟨w,h⟩ (fun e i j=>closed (.inl (t,e)) i j)
  have hlocal (k : Fin 4) (hk : k.val<2) (t : Fin 5) (i : Copy) (hi : i∈band k t) (j : Copy) (hj : j∈band k t) (h : B i) : B j := by
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hi; obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hj
    let idx:Fin (4-degree H.edge v):=⟨k.val,by omega⟩
    exact spread _ v (closed (.inr ⟨v,idx,t⟩) a b (h v))
  have root : B (0,0) := by
    by_contra h; have no:=band_connected (fun u=>¬B u) h (fun k hk t i hi j hj ni bj=>ni (hlocal k hk t j hj i hi bj)); exact no c (spread c x hx)
  rintro ⟨t,y⟩; exact band_connected B root hlocal t y

theorem reg_coloring (H : Loose V E) : (∃a:Vertex V→Bool,∀e,proper a (reg H e)) ↔ ∃b:V→Bool,∀e,proper b (H.edge e) := by
  constructor
  · rintro ⟨a,h⟩; exact ⟨fun v=>a ((0,0),v),fun e=>h (.inl ((0,0),e))⟩
  · rintro ⟨b,h⟩; refine ⟨fun p=>b p.2 ^^ flip p.1,?_⟩; rintro (⟨c,e⟩|⟨v,k,t⟩)
    · have z:=h e; cases hh:flip c <;> simpa [reg,proper,hh] using z
    · exact band_twocolor (b v) (cls k) t

theorem reg_size (H : Loose V E) : Fintype.card (Vertex V)=15*Fintype.card V ∧
    Fintype.card (Edges H)≤15*Fintype.card E+20*Fintype.card V := by
  classical
  constructor
  · simp [Vertex,Copy]
  · simp [Edges,Copy,Fintype.card_sigma]
    calc _ ≤ ∑_v:V,20 := Finset.sum_le_sum (fun v _=>by have h : 4-degree H.edge v≤4 := Nat.sub_le ..; omega)
         _ = _ := by simp [Nat.mul_comm]

end RegularPositiveNAECore.Gadget

-- RegularInstance
noncomputable section
namespace RegularPositiveNAECore.Gadget
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def code (V : Type*) [Fintype V] : V ≃ Fin (Fintype.card V) := Fintype.equivFin _
def encodeEdges (edge : E→Fin 3→V) (j : Fin (Fintype.card E)) (p : Fin 3) := code V (edge ((code E).symm j) p)

private theorem in_ends (edge : E→Fin 3→V) (e : Fin (Fintype.card E)) (v : Fin (Fintype.card V)) :
    v∈edgeVars (encodeEdges edge) e ↔ (code V).symm v∈ends (edge ((code E).symm e)) := by
  simp [edgeVars,ends,encodeEdges,Equiv.apply_eq_iff_eq_symm_apply]
private theorem encDegree (edge : E→Fin 3→V) (v : Fin (Fintype.card V)) :
    (Finset.univ.filter (fun e=>v∈edgeVars (encodeEdges edge) e)).card=degree edge ((code V).symm v) := by
  classical
  unfold degree; simp only [Finset.card_filter]; symm; apply Fintype.sum_equiv (code E); intro e; simp [in_ends]

/-- Pair uniqueness and genuine slot injectivity imply both simplicity and the
    original intersection-cardinality bound; no edge labels are quotiented. -/
private theorem linear_iff (f : E→Fin 3→V) (p : pairUnique f) (e g : E) (neq : e≠g) : (ends (f e)∩ends (f g)).card≤1 := by
  apply Finset.card_le_one.mpr; intro a ha b hb; rcases Finset.mem_inter.mp ha with ⟨al,ar⟩; rcases Finset.mem_inter.mp hb with ⟨bl,br⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp al; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp bl
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp ar; obtain ⟨l,_,hl⟩:=Finset.mem_image.mp br
  by_contra ab; exact neq (p e g i j k l hk.symm hl.symm (fun v=>ab (congrArg (f e) v)))

def asInstance (H : Loose V E) : R4Instance (Fintype.card (Vertex V)) (Fintype.card (Edges H)) := by
  classical
  let v:=Classical.choose H.bridge; have dv : degree H.edge v≤2 := Classical.choose_spec H.bridge
  let f:=encodeEdges (reg H)
  have ends_mem (r : Fin (Fintype.card (Edges H))) (i : Fin 3) : f r i∈edgeVars f r := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have inj (r : Fin (Fintype.card (Edges H))) : Function.Injective (f r) := (code (Vertex V)).injective.comp (reg_inj H _)
  have p : pairUnique f := by
    intro e g a b c d h k ab; apply (code (Edges H)).symm.injective
    exact reg_pair H _ _ _ _ _ _ ((code (Vertex V)).injective h) ((code (Vertex V)).injective k) ab
  apply R4Instance.mk (edge:=f)
  · exact Fintype.card_pos_iff.mpr ⟨((0,0),v)⟩
  · exact Fintype.card_pos_iff.mpr ⟨Sum.inr ⟨v,(⟨0,by omega⟩,0)⟩⟩
  · exact inj
  · intro e g h; have a:=ends_mem e 0; have b:=ends_mem e 1; rw [h] at a b
    obtain ⟨k,_,hk⟩:=Finset.mem_image.mp a; obtain ⟨l,_,hl⟩:=Finset.mem_image.mp b; exact p e g 0 1 k l hk.symm hl.symm (by decide)
  · exact linear_iff f p
  · intro v; rw [encDegree]; exact reg_degree H _ _
  · intro S hn hnot; by_contra miss
    obtain ⟨z,hz⟩:=hn; let inS (x : Vertex V):=code (Vertex V) x∈S
    have all:=reg_conn H inS ⟨(code _).symm z,by simpa [inS] using hz⟩ (by
      intro e i j hi; by_contra hj
      have s (k : Fin 3) : code (Vertex V) (reg H e k)∈edgeVars f (code (Edges H) e) := by simpa only [f,encodeEdges,Equiv.symm_apply_apply] using ends_mem (code (Edges H) e) k
      exact miss ⟨_,hi,_,hj,code (Edges H) e,s i,s j⟩)
    exact hnot (Finset.eq_univ_of_forall (fun x=>by simpa [inS] using all ((code _).symm x)))

end RegularPositiveNAECore.Gadget

-- NAELemmas
namespace RegularPositiveNAECore

open Classical

/-- A positive three-variable NAE factor evaluates to zero precisely on the
 two monochromatic Boolean assignments. -/
theorem naeFactor_eval_bool {n : Nat} (a : Fin n → Bool)
    (x y z : Fin n) :
    MvPolynomial.eval (boolPoint a) (naeFactor x y z) =
      if a x = a y ∧ a y = a z then 0 else 1 := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [naeFactor, boolPoint, hx, hy, hz] <;> decide

/-- Evaluation distributes over the full factor product, so on the Boolean
cube it is exactly the indicator that every edge is non-monochromatic. -/
theorem regularNAEProduct_eval_bool {n m : Nat} (H : R4Instance n m)
    (a : Fin n → Bool) :
    MvPolynomial.eval (boolPoint a) (regularNAEProduct H) =
      ∏ e : Fin m,
        (if a (H.edge e 0) = a (H.edge e 1) ∧
            a (H.edge e 1) = a (H.edge e 2) then 0 else 1) := by
  simp [regularNAEProduct, naeFactor_eval_bool]

/-- Boolean-zero of the whole product is precisely the absence of a proper
two-coloring: every Boolean assignment has a monochromatic edge. -/
theorem booleanZero_regularNAEProduct_iff_no_nae_coloring
    {n m : Nat} (H : R4Instance n m) :
    BooleanZero (regularNAEProduct H) ↔
      ∀ a : Fin n → Bool, ∃ e : Fin m,
        a (H.edge e 0) = a (H.edge e 1) ∧
          a (H.edge e 1) = a (H.edge e 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [BooleanZero, regularNAEProduct_eval_bool]
  constructor
  · intro h a
    have ha := h a
    rw [Finset.prod_eq_zero_iff] at ha
    simpa using ha
  · intro h a
    obtain ⟨e, he⟩ := h a
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]

end RegularPositiveNAECore

-- RegularProduct
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {n : ℕ}

def prodOn {α β : Type*} [Fintype β] (f : β→Fin 3→α) (y : α→Poly (Fin n)) := ∏e:β,naeVal (y (f e 0)) (y (f e 1)) (y (f e 2))
def liftColor (x : V→Poly (Fin n)) (p : Vertex V) := if flip p.1 then 1+x p.2 else x p.2

private theorem alt {n : ℕ} (t : Poly (Fin n)) : naeVal t (1+t) t=1+(t^2+t) := by
  have h3 : (3:Poly (Fin n))=1 := by rw [show (3:Poly (Fin n))=2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),zero_add]
  have h5 : (5:Poly (Fin n))=1 := by rw [show (5:Poly (Fin n))=2*2+1 by norm_num]; simp only [CharTwo.two_eq_zero (R:=Poly (Fin n)),mul_zero,zero_add]
  dsimp [naeVal]; ring_nf <;> simp [h3,h5]

theorem reg_product (H : Loose V E) (x : V→Poly (Fin n)) :
    prodOn (reg H) (liftColor x)=(prodOn H.edge x)^15 * ∏v:V,(1+((x v)^2+x v))^((4-degree H.edge v)*5) := by
  let f (e : Edges H):=naeVal (liftColor x (reg H e 0)) (liftColor x (reg H e 1)) (liftColor x (reg H e 2))
  have h (c : Copy) (e : E) : f (.inl (c,e))=naeVal (x (H.edge e 0)) (x (H.edge e 1)) (x (H.edge e 2)) := by
    cases hc:flip c <;> simp [f,reg,liftColor,hc,complement_poly]
  have v (w : V) (j : Fin (4-degree H.edge w)) (t : Fin 5) : f (.inr ⟨w,j,t⟩)=1+((x w)^2+x w) := by
    change naeVal (x w) (1+x w) (x w)=_; exact alt _
  have horiz : (∏j:Copy×E,f (.inl j))=(prodOn H.edge x)^15 := by
    rw [Fintype.prod_prod_type]; simp_rw [h]; change (∏_c:Copy,prodOn H.edge x)=_; simp [Copy]
  have vertical : (∏j:Σw:V,Fin (4-degree H.edge w)×Fin 5, f (.inr j))=∏w:V,(1+((x w)^2+x w))^((4-degree H.edge w)*5) := by
    rw [Fintype.prod_sigma]; apply Finset.prod_congr rfl; intro w _; rw [Fintype.prod_prod_type]; simp [v,pow_mul,Nat.mul_comm]
  change (∏e:Edges H,f e)=_; rw [Fintype.prod_sum_type]; exact congrArg₂ (·*·) horiz vertical

theorem instance_product (H : Loose V E) (x : V→Poly (Fin n)) :
    aeval (fun i=>liftColor x ((code (Vertex V)).symm i)) (regularNAEProduct (asInstance H))=
      (prodOn H.edge x)^15 * ∏v:V,(1+((x v)^2+x v))^((4-degree H.edge v)*5) := by
  rw [←reg_product,regularNAEProduct,map_prod]; unfold prodOn; symm
  apply Fintype.prod_equiv (code (Edges H)); intro e
  change _=aeval _ (naeFactor (encodeEdges (reg H) (code _ e) 0) (encodeEdges (reg H) (code _ e) 1) (encodeEdges (reg H) (code _ e) 2))
  simp [naeFactor,naeVal,encodeEdges]

theorem instance_zero (H : Loose V E) (uns : ¬∃b:V→Bool,∀r,proper b (H.edge r)) : BooleanZero (regularNAEProduct (asInstance H)) := by
  rw [booleanZero_regularNAEProduct_iff_no_nae_coloring]; intro col; by_contra miss
  apply uns; apply (reg_coloring H).mp
  refine ⟨fun x=>col (code (Vertex V) x),?_⟩; intro e mono; apply miss
  refine ⟨code (Edges H) e,?_⟩
  change col (encodeEdges (reg H) (code _ e) 0)=col (encodeEdges (reg H) (code _ e) 1) ∧ col (encodeEdges (reg H) (code _ e) 1)=col (encodeEdges (reg H) (code _ e) 2)
  simpa [encodeEdges] using mono

end RegularPositiveNAECore.Gadget

-- FanoExpansion
noncomputable section
namespace RegularPositiveNAECore.Gadget
variable {V C R : Type*} [Fintype V] [Fintype C] [Fintype R] [DecidableEq V] [DecidableEq C] [DecidableEq R]

structure Mixed (V C R : Type*) [Fintype C] [Fintype R] [DecidableEq V] where
  eqs : C→(Fin 3↪V)
  raw : R→(Fin 3↪V)
  bound : ∀v,degree (fun c=>eqs c) v+degree (fun r=>raw r) v≤2
  free : ∃v,degree (fun c=>eqs c) v+degree (fun r=>raw r) v≤1
  raw_pair : pairUnique (fun r=>raw r)
  connected : conn (Sum.elim (fun c=>(eqs c : Fin 3→V)) (fun r=>(raw r : Fin 3→V)))

abbrev XV (V C : Type*) := V ⊕ (C×Fin 4)
abbrev XE (C R : Type*) := (C×Fin 6) ⊕ R

def include7 (M : Mixed V C R) (c : C) (p : Fin 7) : XV V C := Fin.addCases (motive:=fun _ : Fin (3+4)=>XV V C) (fun i : Fin 3=>Sum.inl (M.eqs c i)) (fun j : Fin 4=>Sum.inr (c,j)) p
def expandEdge (M : Mixed V C R) : XE C R→Fin 3→XV V C := Sum.elim (fun cr i=>include7 M cr.1 (fano cr.2 i)) (fun r i=>Sum.inl (M.raw r i))
theorem incL (M : Mixed V C R) (c : C) (i : Fin 3) : include7 M c (Fin.castAdd 4 i)=Sum.inl (M.eqs c i) := Fin.addCases_left i
theorem incR (M : Mixed V C R) (c : C) (j : Fin 4) : include7 M c (Fin.natAdd 3 j)=Sum.inr (c,j) := Fin.addCases_right j

private theorem inc_left (M : Mixed V C R) (c : C) (p : Fin 7) (v : V) :
    include7 M c p=Sum.inl v ↔ ∃k:Fin 3,p=Fin.castAdd 4 k ∧ M.eqs c k=v := by
  refine Fin.addCases (motive:=fun t=>include7 M c t=Sum.inl v ↔ ∃k:Fin 3,t=Fin.castAdd 4 k ∧ M.eqs c k=v) (fun i : Fin 3=>?_) (fun i : Fin 4=>?_) p <;> simp [incL,incR]
  · constructor
    · intro h; exact ⟨i,rfl,h⟩
    · rintro ⟨k,h,hk⟩
      have eq : i=k := Fin.ext (congrArg (fun x : Fin 7=>x.val) h); exact eq.symm ▸ hk
  · intro k h; have bad := congrArg Fin.val h; change 3+i.val=k.val at bad; omega
private theorem inc_right (M : Mixed V C R) (c : C) (p : Fin 7) (d : C) (j : Fin 4) :
    include7 M c p=Sum.inr (d,j) ↔ c=d ∧ p=Fin.natAdd 3 j := by
  refine Fin.addCases (motive:=fun t=>include7 M c t=Sum.inr (d,j) ↔ c=d ∧ t=Fin.natAdd 3 j) (fun i : Fin 3=>?_) (fun i : Fin 4=>?_) p <;> simp [incL,incR]
  · intro _ h; have bad := congrArg Fin.val h; change i.val=3+j.val at bad; omega
  · intro _; constructor
    · rintro rfl; rfl
    · intro h; have eq := congrArg Fin.val h; change 3+i.val=3+j.val at eq; apply Fin.ext; omega
private theorem inc_inj (M : Mixed V C R) (c : C) : Function.Injective (include7 M c) := by
  intro p q h; cases he:include7 M c q with
  | inl v=>
    obtain ⟨i,hi,hv⟩:=(inc_left ..).mp (h.trans he); obtain ⟨j,hj,jv⟩:=(inc_left ..).mp he
    exact hi.trans ((congrArg (Fin.castAdd 4) ((M.eqs c).injective (hv.trans jv.symm))).trans hj.symm)
  | inr v=>exact ((inc_right ..).mp (h.trans he)).2.trans ((inc_right ..).mp he).2.symm

def port0 (r : Fin 6) : Fin 3:=⟨(fano r 0).val,(fano_ports r 0).mpr rfl⟩
private theorem only_zero (M : Mixed V C R) {c : C} {r : Fin 6} {i : Fin 3} {v : V} (h : include7 M c (fano r i)=Sum.inl v) : i=0 := by
  obtain ⟨j,hj,_⟩:=(inc_left ..).mp h; apply (fano_ports r i).mp; rw [hj]; exact j.isLt

private theorem e_inj (M : Mixed V C R) (e : XE C R) : Function.Injective (expandEdge M e) := by
  rcases e with ⟨c,r⟩|r; exact (inc_inj M c).comp (fano_inj r); exact Sum.inl_injective.comp (M.raw r).injective

private theorem same_core (M : Mixed V C R) (c d : C) {r s : Fin 6} {a b i j : Fin 3}
    (h : include7 M c (fano r a)=include7 M d (fano s i)) (k : include7 M c (fano r b)=include7 M d (fano s j)) (ab : a≠b) : c=d := by
  by_contra cd
  have term (a i : Fin 3) (eq : include7 M c (fano r a)=include7 M d (fano s i)) : a=0 := by
    cases he:include7 M c (fano r a) with
    | inl v=>exact only_zero M he
    | inr p=>
      have cp := ((inc_right ..).mp he).1
      have dp := ((inc_right ..).mp (eq.symm.trans he)).1
      exact False.elim (cd (cp.trans dp.symm))
  exact ab ((term a i h).trans (term b j k).symm)

private theorem e_pair (M : Mixed V C R) : pairUnique (expandEdge M) := by
  intro e f a b i j h k ab
  rcases e with ⟨c,r⟩|r <;> rcases f with ⟨d,s⟩|s
  · have cd:=same_core M c d h k ab; subst d
    have hr : fano r a=fano s i := inc_inj M c h; have hs : fano r b=fano s j := inc_inj M c k
    suffices r=s by rw [this]
    by_contra ne; have card:=Finset.card_le_one.mp (fano_linear r s ne)
    have mem (r : Fin 6) (k : Fin 3) : fano r k∈ends (fano r) := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    exact ab (fano_inj r (card _ (Finset.mem_inter.mpr ⟨mem r a,hr ▸ mem s i⟩) _ (Finset.mem_inter.mpr ⟨mem r b,hs ▸ mem s j⟩)))
  · exact False.elim (ab ((only_zero M h).trans (only_zero M k).symm))
  · have ij : i=j := (only_zero M h.symm).trans (only_zero M k.symm).symm
    exact False.elim (ab ((M.raw r).injective (Sum.inl.inj (h.trans ((congrArg (expandEdge M (.inl (d,s))) ij).trans k.symm)))))
  · exact congrArg Sum.inr (M.raw_pair r s a b i j (Sum.inl.inj h) (Sum.inl.inj k) ab)

private theorem local_degree {U W : Type*} [Fintype W] [DecidableEq U] (f : W→Fin 3→U) (v : U) : degree f v=∑e:W,if v∈ends (f e) then 1 else 0 := by classical simp [degree]
private theorem local_left (M : Mixed V C R) (c : C) (v : V) :
    (∑r:Fin 6,if (Sum.inl v:XV V C)∈ends (expandEdge M (.inl (c,r))) then 1 else 0 : ℕ) = if v∈ends (M.eqs c) then 2 else 0 := by
  by_cases hv:v∈ends (M.eqs c)
  · obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hv; subst v
    have iff' (r : Fin 6) : (Sum.inl (M.eqs c p):XV V C)∈ends (expandEdge M (.inl (c,r))) ↔ (Fin.castAdd 4 p)∈ends (fano r) := by
      constructor
      · intro h; obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h; obtain ⟨j,eq,eq'⟩:=(inc_left ..).mp hi; have jp:= (M.eqs c).injective eq'; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,jp ▸ eq⟩
      · intro h; obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(inc_left ..).mpr ⟨p,hi,rfl⟩⟩
    simp_rw [iff']; rw [if_pos hv]; have fd:=fano_degrees (Fin.castAdd 4 p)
    rw [Finset.card_filter,if_pos (show (Fin.castAdd 4 p).val<3 from p.isLt)] at fd; exact fd
  · have none (r : Fin 6) : (Sum.inl v:XV V C)∉ends (expandEdge M (.inl (c,r))) := by
      intro h; obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h; obtain ⟨j,_,eq⟩:=(inc_left ..).mp hi; exact hv (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩)
    simp [none,hv]

private theorem degree_orig (M : Mixed V C R) (v : V) : degree (expandEdge M) (Sum.inl v)=2*degree (fun c=>M.eqs c) v+degree (fun r=>M.raw r) v := by
  classical
  have raw (r : R) : (Sum.inl v:XV V C)∈ends (expandEdge M (.inr r)) ↔ v∈ends (M.raw r) := by simp [ends,expandEdge]
  simp_rw [local_degree]; rw [Fintype.sum_sum_type,Fintype.sum_prod_type]; simp_rw [local_left,raw]; congr 1
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split <;> simp_all

private theorem degree_int (M : Mixed V C R) (c : C) (j : Fin 4) : degree (expandEdge M) (Sum.inr (c,j))=3 := by
  classical
  have raw (r : R) : (Sum.inr (c,j):XV V C)∉ends (expandEdge M (.inr r)) := by simp [ends,expandEdge]
  have iv (d : C) (r : Fin 6) : (Sum.inr (c,j):XV V C)∈ends (expandEdge M (.inl (d,r))) ↔ d=c ∧ Fin.natAdd 3 j∈ends (fano r) := by
    simp only [ends,Finset.mem_image,Finset.mem_univ,true_and]; change (∃i,include7 M d (fano r i)=_ ) ↔ _; simp_rw [inc_right]; grind
  rw [local_degree,Fintype.sum_sum_type,Fintype.sum_prod_type]; simp_rw [iv,raw,if_false,ite_and]
  simp only [Finset.sum_const_zero,add_zero,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have fd:=fano_degrees (Fin.natAdd 3 j); rw [Finset.card_filter,if_neg (show ¬(Fin.natAdd 3 j).val<3 by change ¬ 3+j.val<3; omega)] at fd; exact fd

private theorem fano_connected (A : Fin 7→Prop) (hA : ∃v,A v) (h : ∀r a b,A (fano r a)→A (fano r b)) : ∀v,A v := by
  have grow (B : Fin 7→Prop) (root : B 0) (cl : ∀r a b,B (fano r a)→B (fano r b)) : ∀v,B v := by
    have h3:B 3:=cl 0 0 1 root; have h4:B 4:=cl 0 0 2 root; have h5:B 5:=cl 1 0 1 root; have h6:B 6:=cl 1 0 2 root
    have h1:B 1:=cl 2 1 0 h3; have h2:B 2:=cl 4 1 0 h3; intro v; fin_cases v <;> assumption
  apply grow A _ h; by_contra root; obtain ⟨t,ht⟩:=hA; exact grow (fun x=>¬A x) root (fun r a b na hb=>na (h r b a hb)) t ht

private theorem expanded_conn (M : Mixed V C R) : conn (expandEdge M) := by
  intro A hA closed
  have spread (c : C) (t : Fin 7) (ht : A (include7 M c t)) : ∀p,A (include7 M c p) := fano_connected (fun i=>A (include7 M c i)) ⟨t,ht⟩ (fun r a b=>closed (.inl (c,r)) a b)
  have seed : ∃v,A (Sum.inl v) := by
    obtain ⟨x,hx⟩:=hA; rcases x with v|⟨c,j⟩; exact ⟨v,hx⟩
    exact ⟨M.eqs c 0,by simpa only [incL] using spread c (Fin.natAdd 3 j) (by simpa only [incR] using hx) (Fin.castAdd 4 0)⟩
  have all:=M.connected (fun v=>A (Sum.inl v)) seed (by
    rintro (c|r) i j hi
    · simpa [include7] using spread c (Fin.castAdd 4 i) (by simpa [include7] using hi) (Fin.castAdd 4 j)
    · exact closed (.inr r) i j hi)
  rintro (v|⟨c,j⟩); exact all v
  simpa only [incR] using spread c (Fin.castAdd 4 0) (by simpa only [incL] using all (M.eqs c 0)) (Fin.natAdd 3 j)

def expanded (M : Mixed V C R) : Loose (XV V C) (XE C R) := ⟨expandEdge M,e_inj M,e_pair M,by
  rintro (v|⟨c,j⟩); rw [degree_orig]; have:=M.bound v; omega; rw [degree_int]; decide,by
  obtain ⟨v,hv⟩:=M.free; exact ⟨Sum.inl v,by rw [degree_orig]; omega⟩,expanded_conn M⟩

theorem expanded_size (M : Mixed V C R) : Fintype.card (XV V C)=Fintype.card V+4*Fintype.card C ∧ Fintype.card (XE C R)=6*Fintype.card C+Fintype.card R := by simp [XV,XE,Nat.mul_comm]

end RegularPositiveNAECore.Gadget

-- MixedBus
noncomputable section
namespace RegularPositiveNAECore.Gadget.Bus
variable {w q : ℕ}

private theorem degree_le_near (s : Fin q→Fin 3→Fin w) (p : Port w q) :
    degree (fun c=>slots s (.inl c)) p+degree (fun r=>slots s (.inr r)) p≤(near p).card := by
  let whole := Finset.univ.filter (fun r:Row w q=>p∈ends (slots s r))
  have sub : whole⊆near p := by intro r hr; obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hr).2; rw [←hi]; exact in_near s r i
  apply le_trans _ (Finset.card_le_card sub); apply le_of_eq
  unfold degree; dsimp only [whole]; simp only [Finset.card_filter,Fintype.sum_sum_type]

private theorem semantics {α : Type*} (s : Fin q→Fin 3→Fin w) (A : Port w q→α)
    (eq : ∀j:Fin w,∀k:Fin (3*q),A (.inl (j,k.castSucc))=A (.inl (j,k.succ)) ∧ A (.inl (j,k.castSucc))=A (.inr (j,k))) :
    (∀j:Fin w,∀k:Fin (3*q+1),A (.inl (j,k))=A (.inl (j,0))) ∧ (∀j:Fin w,∀k:Fin (3*q),A (.inr (j,k))=A (.inl (j,0))) := by
  have tree (j : Fin w) (k : ℕ) (hk : k<3*q+1) : A (.inl (j,⟨k,hk⟩))=A (.inl (j,0)) := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      have h : k<3*q := by omega
      exact (eq j ⟨k,h⟩).1.symm.trans (ih (by omega))
  exact ⟨fun j k=>tree j k.val k.isLt,fun j k=>(eq j k).2.symm.trans (tree _ _ (by omega))⟩

private theorem bus_conn (s : Fin q→Fin 3→Fin w) (c : conn s) : conn (Sum.elim (fun k=>(slots s (.inl k) : Fin 3→Port w q)) (fun r=>(slots s (.inr r) : Fin 3→Port w q))) := by
  intro A ha closed
  have both (j : Fin w) (k : Fin (3*q)) (a b : Fin 3) : A (splitter j k a)=A (splitter j k b) := propext ⟨closed (.inl (j,k)) a b,closed (.inl (j,k)) b a⟩
  obtain ⟨trunk,leaf⟩:=semantics s A (fun j k=>⟨both j k 0 1,both j k 0 2⟩)
  let B (j : Fin w):=A (.inl (j,0))
  have seed : ∃j,B j := by
    obtain ⟨p,h⟩:=ha; rcases p with ⟨j,k⟩|⟨j,k⟩
    · exact ⟨j,Eq.mp (trunk j k) h⟩
    · exact ⟨j,Eq.mp (leaf j k) h⟩
  have all:=c B seed (by
    intro r i j hi; have ce:=closed (.inr r) i j
    change (A (.inr (s r i,tick r i))→A (.inr (s r j,tick r j))) at ce
    rw [leaf,leaf] at ce; exact ce hi)
  rintro (⟨j,k⟩|⟨j,k⟩); exact (trunk j k).symm ▸ all j; exact (leaf j k).symm ▸ all j

def mixedBus (s : Fin q→Fin 3→Fin w) (pos : 0<w) (c : conn s) : Mixed (Port w q) (Fin w×Fin (3*q)) (Fin q) where
  eqs := fun j=>slots s (.inl j)
  raw := fun j=>slots s (.inr j)
  bound := fun p=>(degree_le_near s p).trans (near_card p)
  free := by
    let p : Port w q:=.inl (⟨0,pos⟩,0); refine ⟨p,(degree_le_near s p).trans ?_⟩; simp only [p,near]; split <;> simp
  raw_pair := by intro r t a b i j h _ _; have eq : tick r a=tick t i := (Prod.mk.inj (Sum.inr.inj h)).2; apply Fin.ext; simpa only [tick_div] using congrArg (fun v : Fin (3*q)=>v.val/3) eq
  connected := bus_conn s c

def wire {w q : ℕ} : Port w q→Fin w := Sum.elim Prod.fst Prod.fst

theorem bus_conflict (s : Fin q→Fin 3→Fin w) (a : Port w q→Bool)
    (eq : ∀j:Fin w×Fin (3*q),a (slots s (.inl j) 0)=a (slots s (.inl j) 1) ∧ a (slots s (.inl j) 1)=a (slots s (.inl j) 2))
    (ok : ∀r,proper a (slots s (.inr r))) : ∃b:Fin w→Bool,∀r,proper b (s r) := by
  obtain ⟨_,leaf⟩:=semantics s a (fun j k=>⟨(eq (j,k)).1,(eq (j,k)).1.trans (eq (j,k)).2⟩)
  refine ⟨fun j=>a (.inl (j,0)),?_⟩; intro r
  have h:=ok r; change ¬(a (.inr (s r 0,tick r 0))=a (.inr (s r 1,tick r 1)) ∧ a (.inr (s r 1,tick r 1))=a (.inr (s r 2,tick r 2))) at h
  simpa only [proper,leaf] using h

end RegularPositiveNAECore.Gadget.Bus

-- PositiveProjection
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Projection
variable {w q n : ℕ}
abbrev Split (w q : ℕ) := Fin w×Fin (3*q)
abbrev LV (w q : ℕ) := XV (Bus.Port w q) (Split w q)
abbrev LE (w q : ℕ) := XE (Split w q) (Fin q)
abbrev net (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) := expanded (Bus.mixedBus s h c)

theorem mix_of_coloring {V C R : Type*} [Fintype V] [Fintype C] [Fintype R] [DecidableEq V] [DecidableEq C] [DecidableEq R] (M : Mixed V C R) (b : XV V C→Bool) (ok : ∀e,proper b ((expanded M).edge e)) :
    let a (v : V):=b (.inl v); (∀c,a (M.eqs c 0)=a (M.eqs c 1) ∧ a (M.eqs c 1)=a (M.eqs c 2)) ∧ ∀r,proper a (M.raw r) := by
  refine ⟨?_,fun r=>ok (.inr r)⟩; intro c
  have f:=fano_forces (fun t=>b (include7 M c t)) (fun r=>ok (.inl (c,r)))
  change b (include7 M c (Fin.castAdd 4 0))=b (include7 M c (Fin.castAdd 4 1)) ∧ b (include7 M c (Fin.castAdd 4 1))=b (include7 M c (Fin.castAdd 4 2)) at f
  simpa only [incL] using f

theorem zero (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) (no : ¬∃a:Fin w→Bool,∀r,proper a (s r)) : BooleanZero (regularNAEProduct (asInstance (net s h c))) := by
  apply instance_zero; rintro ⟨b,ok⟩; obtain ⟨eq,raw⟩:=mix_of_coloring (Bus.mixedBus s h c) b ok
  exact no (Bus.bus_conflict s (fun v=>b (.inl v)) eq raw)

def looseWire : LV w q→Fin w := Sum.elim Bus.wire (fun z=>z.1.1)
def looseVal (x : Fin w→Poly (Fin n)) : LV w q→Poly (Fin n) := Sum.elim (fun v=>x (Bus.wire v)) (fun z=>1+x z.1.1)
def idxVal (x : Fin w→Poly (Fin n)) (i : Fin (Fintype.card (Vertex (LV w q)))) := liftColor (looseVal x) ((code _).symm i)

theorem defect_sign (a : Poly (Fin n)) : (1+a)^2+(1+a)=a^2+a := by rw [add_sq]; simp [CharTwo.two_eq_zero,add_left_comm,add_comm,CharTwo.add_self_eq_zero]
theorem double_sign (a : Poly (Fin n)) : 1+(1+a)=a := by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem shadow_vertex (x : Fin w→Poly (Fin n)) (i : Fin (Fintype.card (Vertex (LV w q)))) : ∃j:Fin w,idxVal x i=x j ∨ idxVal x i=1+x j := by
  unfold idxVal; rcases (code (Vertex (LV w q))).symm i with ⟨c,z⟩
  rcases z with v|⟨v,k⟩ <;> cases hh:flip c <;> simp [liftColor,looseVal,hh,double_sign] <;> aesop

private theorem low (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) (x : Fin w→Poly (Fin n)) (v : Split w q) (p : Fin 7) :
    looseVal x (include7 (Bus.mixedBus s h c) v p)=if p.val<3 then x v.1 else 1+x v.1 := by
  refine Fin.addCases (motive:=fun t=>looseVal x (include7 (Bus.mixedBus s h c) v t)=if t.val<3 then x v.1 else 1+x v.1) (fun i : Fin 3=>?_) (fun j : Fin 4=>?_) p
  · rw [incL,if_pos (show (Fin.castAdd 4 i).val<3 from i.isLt)]; rcases v with ⟨a,k⟩; fin_cases i <;> rfl
  · rw [incR,if_neg (show ¬(Fin.natAdd 3 j).val<3 by change ¬3+j.val<3; omega)]; rfl

def classOf (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) : Edges (net s h c)→Fin q ⊕ Fin w
  | .inl (_, .inl (v,_))=>.inr v.1
  | .inl (_, .inr r)=>.inl r
  | .inr ⟨v,_⟩=>.inr (looseWire v)

def rawVal (s : Fin q→Fin 3→Fin w) (x : Fin w→Poly (Fin n)) (r : Fin q) := naeVal (x (s r 0)) (x (s r 1)) (x (s r 2))

theorem edge_value (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) (x : Fin w→Poly (Fin n)) (e : Edges (net s h c)) :
    let f (i : Fin 3):=liftColor (looseVal x) (reg (net s h c) e i);
    naeVal (f 0) (f 1) (f 2)=Sum.elim (rawVal s x) (fun j=>1+((x j)^2+x j)) (classOf s h c e) := by
  dsimp only
  rcases e with ⟨t,e⟩|⟨v,k,u⟩
  · have base (i : Fin 3) : liftColor (looseVal x) (reg (net s h c) (.inl (t,e)) i)=if flip t then 1+looseVal x ((net s h c).edge e i) else looseVal x ((net s h c).edge e i) := rfl
    simp only [base]; split <;> try rw [complement_poly]
    all_goals rcases e with ⟨v,r⟩|r
    all_goals first | rfl | change naeVal (looseVal x (include7 _ v (fano r 0))) (looseVal x (include7 _ v (fano r 1))) (looseVal x (include7 _ v (fano r 2)))=_; simp only [low,fano_ports,if_true,if_false,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide]; exact fano_poly _
  · let z:=looseVal x v
    change naeVal z (1+z) z=1+((x (looseWire v))^2+x (looseWire v))
    have symm : naeVal z (1+z) z=naeVal (1+z) z z := by dsimp [naeVal]; ring
    have id := fano_poly (1+z); rw [double_sign,defect_sign] at id; rw [symm,id]
    rcases v with v|t; rfl; dsimp [z,looseVal,looseWire]; rw [defect_sign]

theorem instance_factors (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) (x : Fin w→Poly (Fin n)) :
    aeval (idxVal (q:=q) x) (regularNAEProduct (asInstance (net s h c)))=∏e:Edges (net s h c),Sum.elim (rawVal s x) (fun j=>1+((x j)^2+x j)) (classOf s h c e) := by
  rw [regularNAEProduct,map_prod]; symm; apply Fintype.prod_equiv (code (Edges (net s h c))); intro e
  rw [←edge_value]; change _=aeval _ (naeFactor (encodeEdges (reg (net s h c)) (code _ e) 0) (encodeEdges (reg (net s h c)) (code _ e) 1) (encodeEdges (reg (net s h c)) (code _ e) 2))
  simp [naeFactor,naeVal,encodeEdges,idxVal]

theorem size (s : Fin q→Fin 3→Fin w) (h : 0<w) (c : conn s) :
    Fintype.card (Vertex (LV w q))=15*(w*(3*q+1)+w*(3*q)+4*(w*(3*q))) ∧
    Fintype.card (Edges (net s h c))≤15*(6*(w*(3*q))+q)+20*(w*(3*q+1)+w*(3*q)+4*(w*(3*q))) := by
  obtain ⟨vn,en⟩:=reg_size (net s h c); obtain ⟨vl,el⟩:=expanded_size (Bus.mixedBus s h c)
  rw [vl] at vn; rw [vl,el] at en; simpa [Split,Bus.Port] using And.intro vn en

end RegularPositiveNAECore.Gadget.Projection

-- RawGates
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Raw
abbrev Atom (N G : ℕ) := Fin N ⊕ (Fin G × BooleanCorrectionIPSUniform.Wire.Row)
abbrev V (N G : ℕ) := Bool ⊕ (Atom N G × Bool)
abbrev R (N G : ℕ) := Unit ⊕ ((Atom N G ⊕ V N G) ⊕ (Fin G × BooleanCorrectionIPSUniform.Wire.Row × Bool))
def orig {N G : ℕ} (i : Fin N) (b : Bool) : V N G := .inr (.inl i,b)
def aux {N G : ℕ} (j : Fin G) (r : BooleanCorrectionIPSUniform.Wire.Row) (b : Bool) : V N G := .inr (.inr (j,r),b)
def edges {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n)) (o : Fin P.gates.length) : R (n+P.gates.length) P.gates.length→Fin 3→V (n+P.gates.length) P.gates.length
  | .inl () => ![orig (Fin.natAdd n o) false,.inl false,.inl false]
  | .inr (.inl (.inl a)) => ![.inr (a,false),.inr (a,true),.inr (a,true)]
  | .inr (.inl (.inr v)) => ![v,.inl false,.inl true]
  | .inr (.inr (j,r,b)) =>
    let g:=P.gates[j.val]; let s:=BooleanCorrectionIPSUniform.Wire.slots j g; let l (k : Fin 3):=orig (s k) (r k)
    if BooleanCorrectionIPSUniform.Wire.good g r then ![.inl false,.inl false,.inl true] else
      if b then ![aux j r true,l 2,.inl false] else ![l 0,l 1,aux j r false]

def sign {n : ℕ} (b : Bool) (x : Poly (Fin n)) := if b then 1+x else x
def value {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n)) : V (n+P.gates.length) P.gates.length→Poly (Fin n)
  | .inl b => if b then 1 else 0
  | .inr (.inl i,b) => sign b (BooleanCorrectionIPSUniform.Difference.shadow P i)
  | .inr (.inr (j,r),b) =>
    let s:=BooleanCorrectionIPSUniform.Wire.slots j P.gates[j.val]; let l (k : Fin 3):=sign (r k) (BooleanCorrectionIPSUniform.Difference.shadow P (s k))
    sign b ((1+l 0)*(1+l 1))

end RegularPositiveNAECore.Gadget.Raw

-- RawSoundness
noncomputable section

namespace RegularPositiveNAECore.Gadget.Raw
open MvPolynomial
open BooleanCorrectionIPSUniform (dagPoly)
open BooleanCorrectionIPSUniform.Wire (tseitin_unsat tseitin good slots row_eval origin force)

theorem connected {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n)) (o : Fin P.gates.length) : conn (edges P o) := by
  intro A ha cl v; obtain ⟨u,hu⟩:=ha
  have h : A (.inl false) := cl (.inr (.inl (.inr u))) 0 1 hu
  exact cl (.inr (.inl (.inr v))) 1 0 h

theorem unsat {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n)) (o : Fin P.gates.length) (hz : BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly P o.val)) :
    ¬∃b:V (n+P.gates.length) P.gates.length→Bool,∀e,proper b (edges P o e) := by
  rintro ⟨b,proper_b⟩
  let col (v : V (n+P.gates.length) P.gates.length):=b v ^^ b (.inl false)
  have ok (e) : proper col (edges P o e) := by
    have h:=proper_b e; cases hv:b (.inl false) <;> simpa [col,proper,hv] using h
  have hf : col (.inl false)=false := by simp [col]
  have signLaw (t : Atom (n+P.gates.length) P.gates.length) (u : Bool) :
      col (.inr (t,u))=if u then !(col (.inr (t,false))) else col (.inr (t,false)) := by
    cases u; rfl
    have h:=ok (.inr (.inl (.inl t)))
    change ¬(col (.inr (t,false))=col (.inr (t,true)) ∧ col (.inr (t,true))=col (.inr (t,true))) at h
    cases a:col (.inr (t,false)) <;> cases k:col (.inr (t,true)) <;> simp_all
  let a (v : Fin (n+P.gates.length)):=col (orig v false)
  have hout : a (Fin.natAdd n o)=true := by
    have h:=ok (.inl ()); change ¬(a (Fin.natAdd n o)=col (.inl false) ∧ col (.inl false)=col (.inl false)) at h
    cases hx:a (Fin.natAdd n o) <;> simp_all
  have rejected (j : Fin P.gates.length) (r : BooleanCorrectionIPSUniform.Wire.Row) (bad : good P.gates[j.val] r=false) : ¬∀i,a (slots j P.gates[j.val] i)=r i := by
    intro mt; let s:=slots j P.gates[j.val]
    have lit (i : Fin 3) : col (orig (s i) (r i))=false := by
      have sig:=signLaw (.inl (s i)) (r i)
      change col (orig (s i) (r i)) = if r i then !(a (s i)) else a (s i) at sig
      rw [sig,mt]; cases r i <;> rfl
    have l:=ok (.inr (.inr (j,r,false))); have z:=ok (.inr (.inr (j,r,true)))
    simp only [edges,bad,Bool.false_eq_true,if_false,if_true,Bool.true_eq] at l z
    change ¬(col (orig (s 0) (r 0))=col (orig (s 1) (r 1)) ∧ col (orig (s 1) (r 1))=col (aux j r false)) at l
    change ¬(col (aux j r true)=col (orig (s 2) (r 2)) ∧ col (orig (s 2) (r 2))=col (.inl false)) at z
    have auxNeg:=signLaw (.inr (j,r)) true
    change col (aux j r true)=!(col (aux j r false)) at auxNeg
    rw [lit,lit] at l; rw [lit,hf,auxNeg] at z
    cases he:col (aux j r false) <;> simp_all
  obtain ⟨k,hk⟩:=tseitin_unsat P o hz a
  let C:=(tseitin P o)[k.val]; have hm:C∈tseitin P o:=List.getElem_mem k.isLt
  change eval (BooleanCorrectionIPSUniform.boolPoint a) (BooleanCorrectionIPSUniform.clausePolynomial C)=1 at hk
  rcases (origin P o C).mp hm with eq|⟨j,r,bad,eq⟩
  · rw [eq] at hk; simpa [force,BooleanCorrectionIPSUniform.clausePolynomial,BooleanCorrectionIPSUniform.literalFalsity,BooleanCorrectionIPSUniform.boolPoint,hout,CharTwo.add_self_eq_zero] using hk
  · rw [eq,row_eval,if_neg (rejected j r bad)] at hk; exact zero_ne_one hk

theorem sizes (N G : ℕ) : Fintype.card (V N G)=2+(N+8*G)*2 ∧ Fintype.card (R N G)=1+((N+8*G)+(2+(N+8*G)*2))+16*G := by
  simp [V,R,Atom,BooleanCorrectionIPSUniform.Wire.Row,Fintype.card_fun]; omega

end RegularPositiveNAECore.Gadget.Raw

-- TwoInputCorrection
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget
abbrev P2:=Poly (Fin 2)
private def bx (i : Fin 2) : P2 := (X i)^2+X i
private def cert (q : P2) := ∃a b:P2,q=bx 0*a+bx 1*b
private theorem cert_add {p q : P2} (hp : cert p) (hq : cert q) : cert (p+q) := by
  obtain ⟨a,b,h⟩:=hp; obtain ⟨c,d,k⟩:=hq; exact ⟨a+c,b+d,by rw [h,k]; ring⟩
private theorem cert_mul (r : P2) {p : P2} (hp : cert p) : cert (r*p) := by
  obtain ⟨a,b,h⟩:=hp; exact ⟨r*a,r*b,by rw [h]; ring⟩
private theorem cert_zero : cert 0 := ⟨0,0,by simp⟩
private def elem (x : P2) (b : Bool) : P2 := if b then x else 1+x
def point (a b : Bool) (i : Fin 2) : F2 := if (![a,b] i) then 1 else 0
private def indicator (a b : Bool) : P2 := elem (X 0) a * elem (X 1) b

private theorem cell (a b : Bool) (i : Fin 2) : cert (((X i:P2)+C (point a b i))*indicator a b) := by
  fin_cases i
  · refine ⟨elem (X 1) b,0,?_⟩; cases a <;> cases b <;> simp [point,indicator,elem,bx,pow_two] <;> ring
  · refine ⟨0,elem (X 0) a,?_⟩; cases a <;> cases b <;> simp [point,indicator,elem,bx,pow_two] <;> ring

private theorem on_cell (q : P2) (a b : Bool) : cert ((q+C (eval (point a b) q))*indicator a b) := by
  induction q using MvPolynomial.induction_on with
  | C c=>simpa [CharTwo.add_self_eq_zero] using cert_zero
  | add p q hp hq=>
    convert cert_add hp hq using 1; simp only [map_add]; ring
  | mul_X p i hp=>
    let ep : P2:=C (eval (point a b) p)
    have eq : (p*X i+C (eval (point a b) (p*X i)))*indicator a b = X i*((p+ep)*indicator a b)+ep*((X i+C (point a b i))*indicator a b) := by
      simp only [map_mul,eval_X]
      calc _ = (X i*p+ep*C (point a b i))*indicator a b := by dsimp [ep]; ring
           _ = (X i*p+ep*C (point a b i)+(X i*ep+X i*ep))*indicator a b := by rw [CharTwo.add_self_eq_zero,add_zero]
           _ = _ := by ring
    rw [eq]; exact cert_add (cert_mul (X i) hp) (cert_mul ep (cell a b i))

/-- Constant-arity gadget templates need no unproved global correction principle. -/
theorem two_input_correction (q : P2) (z : ∀a b,eval (point a b) q=0) :
    ∃u v:P2,q=((X 0)^2+X 0)*u+((X 1)^2+X 1)*v := by
  have h (a b : Bool) : cert (q*indicator a b) := by simpa [z] using on_cell q a b
  have one : indicator false false+indicator false true+indicator true false+indicator true true=1 := by
    dsimp [indicator,elem]; ring_nf <;> simp [CharTwo.two_eq_zero,show (4:P2)=0 by rw [show (4:P2)=2*2 by norm_num]; simp only [CharTwo.two_eq_zero (R:=P2),zero_mul]]
  have sum:=cert_add (cert_add (cert_add (h false false) (h false true)) (h true false)) (h true true)
  simp only [←mul_add,one,mul_one] at sum; exact sum

end RegularPositiveNAECore.Gadget

-- TemplateCorrection
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget
open BooleanCorrectionIPSUniform.Construction BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.Difference
abbrev BaseDag:=BooleanCorrectionIPSUniform.DAG

private theorem expression (p : P2) : ∃t:Expr (Fin 2),t.poly=p := by
  induction p using MvPolynomial.induction_on with
  | C c=>rcases (show ∀v:F2,v=0 ∨ v=1 by decide) c with rfl|rfl
         · exact ⟨.add .one .one,by simp [Expr.poly,CharTwo.add_self_eq_zero]⟩
         · exact ⟨.one,by simp [Expr.poly]⟩
  | add p q hp hq=>obtain ⟨t,rfl⟩:=hp; obtain ⟨s,rfl⟩:=hq; exact ⟨.add t s,rfl⟩
  | mul_X p i hp=>obtain ⟨t,rfl⟩:=hp; exact ⟨.mul t (.input i),rfl⟩

private theorem substituted {n : ℕ} (t : Expr (Fin 2)) (x : Fin 2→Poly (Fin n)) (T : BaseDag (Fin n))
    (hx : ∀i,Has T (x i)) : ∃U : BaseDag (Fin n),U.gates.length≤T.gates.length+t.size ∧ (∀p,Has T p→Has U p) ∧ Has U (aeval x t.poly) := by
  induction t generalizing T with
  | input i=>exact ⟨T,by dsimp [Expr.size]; omega,fun _ h=>h,by simpa [Expr.poly] using hx i⟩
  | one=>obtain ⟨U,e,z⟩:=emit T .one trivial; exact ⟨U,e.length.le,fun _ h=>e.keep h,by simpa [Expr.poly,BooleanCorrectionIPSUniform.gateValue] using z⟩
  | add a b ih jh | mul a b ih jh=>
    obtain ⟨A,al,ak,ha⟩:=ih T hx; obtain ⟨B,bl,bk,hb⟩:=jh A (fun i=>ak _ (hx i))
    first | obtain ⟨U,e,hu⟩:=add_nodes (bk _ ha) hb; refine ⟨U,?_,fun p h=>e.keep (bk p (ak p h)),?_⟩; have:=e.length; dsimp only [Expr.size]; omega; simpa [Expr.poly] using hu
          | obtain ⟨U,e,hu⟩:=mul_nodes (bk _ ha) hb; refine ⟨U,?_,fun p h=>e.keep (bk p (ak p h)),?_⟩; have:=e.length; dsimp only [Expr.size]; omega; simpa [Expr.poly] using hu

private theorem moved {n m : ℕ} {F : Fin m→Poly (Fin n)} {T U : BaseDag (Fin n)} {value : Poly (Fin n)} {b : ℕ}
    (r : rep F T value b) (keep : ∀p,Has T p→Has U p) : rep F U value b := by obtain ⟨f,h,hf⟩:=r; exact ⟨f,h,fun i=>⟨keep _ (hf i).1,(hf i).2⟩⟩

/-- The constant depends only on the finite gate library, never on the input
    size, number of target variables, DAG, or substitution degrees. -/
theorem finite_templates {ι : Type*} [Fintype ι] (q : ι→P2) (zero : ∀j a b,eval (point a b) (q j)=0) :
    ∃M : ℕ,∀{n m : ℕ} (F : Fin m→Poly (Fin n)) (T : BaseDag (Fin n)) (j : ι) (x : Fin 2→Poly (Fin n)) (d b : ℕ),
      (∀i,Has T (x i)) → (∀i,(x i).totalDegree≤d) → (∀i,rep F T ((x i)^2+x i) b) →
      ∃U : BaseDag (Fin n),U.gates.length≤T.gates.length+M+3*m ∧ (∀p,Has T p→Has U p) ∧ rep F U (aeval x (q j)) (M*d+b) := by
  classical
  have span (t : ι) : ∃a b:Expr (Fin 2),q t=((X 0)^2+X 0)*a.poly+((X 1)^2+X 1)*b.poly := by
    obtain ⟨u,v,eq⟩:=two_input_correction (q t) (zero t); obtain ⟨a,ha⟩:=expression u; obtain ⟨b,hb⟩:=expression v; exact ⟨a,b,by rwa [ha,hb]⟩
  choose a b eq using span
  let wt (i : ι):=(a i).size+(b i).size+(a i).poly.totalDegree+(b i).poly.totalDegree
  let M:=Finset.univ.sup wt; refine ⟨M,?_⟩; intro n m F T j x d B hx dx ax
  have w : wt j≤M := Finset.le_sup (f:=wt) (Finset.mem_univ j); dsimp [wt] at w
  obtain ⟨A,al,ka,ha⟩:=substituted (a j) x T hx; obtain ⟨C,cl,kc,hc⟩:=substituted (b j) x A (fun i=>ka _ (hx i))
  have da : (aeval x (a j).poly).totalDegree≤M*d := (totalDegree_aeval_le_mul _ _ dx _).trans (Nat.mul_le_mul_right d (by omega))
  have dc : (aeval x (b j).poly).totalDegree≤M*d := (totalDegree_aeval_le_mul _ _ dx _).trans (Nat.mul_le_mul_right d (by omega))
  obtain ⟨U,e,r⟩:=rep_mix (kc _ ha) hc da dc (moved (ax 0) (fun p h=>kc p (ka p h))) (moved (ax 1) (fun p h=>kc p (ka p h))) (le_refl (M*d+B))
  refine ⟨U,?_,fun p h=>e.keep (kc p (ka p h)),?_⟩
  · have lim:=e.cost; omega
  · rw [eq]; simpa only [map_add,map_mul,map_pow,aeval_X,mul_comm] using r

theorem finite_values {ι : Type*} [Fintype ι] (q : ι→P2) :
    ∃M : ℕ,∀{n : ℕ} (T : BaseDag (Fin n)) (j : ι) (x : Fin 2→Poly (Fin n)) (d : ℕ),
      (∀i,Has T (x i)) → (∀i,(x i).totalDegree≤d) →
      (aeval x (q j)).totalDegree≤M*d ∧
      ∃U : BaseDag (Fin n),U.gates.length≤T.gates.length+M ∧ (∀p,Has T p→Has U p) ∧ Has U (aeval x (q j)) := by
  classical
  choose t ht using fun j=>expression (q j)
  let wt (j : ι):=(t j).size+(q j).totalDegree
  let M:=Finset.univ.sup wt; refine ⟨M,?_⟩; intro n T j x d ready deg
  have lim : wt j≤M:=Finset.le_sup (f:=wt) (Finset.mem_univ j); dsimp [wt] at lim
  refine ⟨(totalDegree_aeval_le_mul _ _ deg _).trans (Nat.mul_le_mul_right d (by omega)),?_⟩
  obtain ⟨U,c,k,h⟩:=substituted (t j) x T ready; rw [ht] at h; exact ⟨U,by omega,k,h⟩

end RegularPositiveNAECore.Gadget

-- RawCharts
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Raw.Chart
open BooleanCorrectionIPSUniform.Wire (Row good slots)
open BooleanCorrectionIPSUniform.Difference (shadow shadow_rule gateOp)
variable {S T : Type*} [CommSemiring S] [CommSemiring T]

def tag {n : ℕ} : BooleanCorrectionIPSUniform.Gate (Fin n)→Fin 5
  | .input _=>0 | .zero=>1 | .one=>2 | .add _ _=>3 | .mul _ _=>4
def op (g : Fin 5) (x y : S) : S := ![x,0,1,x+y,x*y] g
def ok (g : Fin 5) (r : Row) : Bool := ![r 0==r 1,!(r 0),r 0,r 0==(r 1 ^^ r 2),r 0==(r 1 && r 2)] g
def sg (b : Bool) (z : S) := if b then 1+z else z
def mid (g : Fin 5) (r : Row) (x y : S) := (1+sg (r 0) (op g x y))*(1+sg (r 1) x)
abbrev VS := (Bool ⊕ Bool) ⊕ ((Fin 5 × Row) × Bool)
abbrev ES := (Unit ⊕ VS) ⊕ ((Fin 5 × Row) × Bool)
def vert : VS→S→S→S
  | .inl (.inl c),_,_=>if c then 1 else 0
  | .inl (.inr b),x,_=>sg b x
  | .inr ((g,r),b),x,y=>sg b (mid g r x y)
def row : ES→S→S→S
  | .inl (.inl ()),_,_=>1
  | .inl (.inr v),x,y=>let z:=vert v x y; naeVal z (1+z) (1+z)
  | .inr ((g,r),b),x,y=>if ok g r then 1 else if b then naeVal (1+mid g r x y) (sg (r 2) y) 0 else naeVal (sg (r 0) (op g x y)) (sg (r 1) x) (mid g r x y)

private theorem map_op (f : S→+*T) (g : Fin 5) (x y : S) : f (op g x y)=op g (f x) (f y) := by fin_cases g <;> simp [op]
private theorem map_sg (f : S→+*T) (b : Bool) (x : S) : f (sg b x)=sg b (f x) := by cases b <;> simp [sg]
private theorem map_mid (f : S→+*T) (g : Fin 5) (r : Row) (x y : S) : f (mid g r x y)=mid g r (f x) (f y) := by simp [mid,map_sg,map_op]
private theorem map_vert (f : S→+*T) (v : VS) (x y : S) : f (vert v x y)=vert v (f x) (f y) := by
  rcases v with (c|b)|⟨⟨g,r⟩,b⟩
  · cases c <;> simp [vert]
  · exact map_sg f b x
  · simp only [vert,map_sg,map_mid]
private theorem map_row (f : S→+*T) (v : ES) (x y : S) : f (row v x y)=row v (f x) (f y) := by
  rcases v with (⟨⟩|v)|⟨⟨g,r⟩,b⟩
  · exact map_one f
  · simp only [row,naeVal,map_one,map_add,map_mul,map_vert]
  · cases hh:ok g r <;> cases b <;> simp only [row,hh,Bool.false_eq_true,if_true,if_false,naeVal,map_one,map_zero,map_mul,map_add,map_sg,map_mid,map_op]

theorem finite_row_ok : ∀v:ES,∀x y:F2,row v x y=1 := by
  rintro ((⟨⟩|v)|⟨⟨g,r⟩,b⟩) x y
  · rfl
  · exact (show ∀z:F2,naeVal z (1+z) (1+z)=1 by decide) (vert v x y)
  · exact (show ∀g:Fin 5,∀r:Row,∀b:Bool,∀x y:F2,row (.inr ((g,r),b)) x y=1 by decide) g r b x y

abbrev Feature := (Bool×VS) ⊕ (VS ⊕ ES)
def localVal : Feature→S→S→S
  | .inl (b,v),x,y=>sg b (vert v x y)
  | .inr (.inl v),x,y=>let z:=vert v x y; 1+(z^2+z)
  | .inr (.inr e),x,y=>row e x y
def localGap (k : Feature) (x y : S) : S := let z:=localVal k x y; match k with | .inl _=>z^2+z | .inr _=>z+1

theorem map_val (f : S→+*T) (k : Feature) (x y : S) : f (localVal k x y)=localVal k (f x) (f y) := by rcases k with ⟨b,v⟩|(v|e) <;> simp [localVal,map_sg,map_vert,map_row]
theorem map_gap (f : S→+*T) (k : Feature) (x y : S) : f (localGap k x y)=localGap k (f x) (f y) := by rcases k <;> simp [localGap,map_val]

theorem gap_zero (k : Feature) (a b : Bool) : eval (point a b) (localGap k (X 0 : Gadget.P2) (X 1))=0 := by
  rw [map_gap]; let x:=eval (point a b) (X 0:Gadget.P2); let y:=eval (point a b) (X 1:Gadget.P2)
  have hx : ∀t:F2,t^2+t=0 := by decide
  rcases k with ⟨z,v⟩|(v|e)
  · exact hx _
  · change (1+((vert v x y)^2+vert v x y))+1=0; rw [hx,add_zero,CharTwo.add_self_eq_zero]
  · change row e x y+1=0; rw [finite_row_ok,CharTwo.add_self_eq_zero]

private theorem ok_tag {n : ℕ} (g : BooleanCorrectionIPSUniform.Gate (Fin n)) (r : Row) : ok (tag g) r=good g r := by cases g <;> rfl
private theorem op_tag {n : ℕ} (g : BooleanCorrectionIPSUniform.Gate (Fin n)) (x y : Poly (Fin n)) : op (tag g) x y=gateOp g x y := by cases g <;> rfl
variable {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n))
abbrev In (P : BooleanCorrectionIPSUniform.DAG (Fin n)) := Fin (n+P.gates.length)
def inputs (j : Fin P.gates.length) : Fin 2→In P := ![slots j P.gates[j.val] 1,slots j P.gates[j.val] 2]
private theorem output_eq (j : Fin P.gates.length) : shadow P (slots j P.gates[j.val] 0)=op (tag P.gates[j.val]) (shadow P (inputs P j 0)) (shadow P (inputs P j 1)) := (shadow_rule P j).trans (op_tag ..).symm

theorem vertex_chart (o : Fin P.gates.length) (v : V (n+P.gates.length) P.gates.length) : ∃k:VS,∃i:Fin 2→In P,value P v=vert k (shadow P (i 0)) (shadow P (i 1)) := by
  rcases v with b|⟨i|⟨j,r⟩,b⟩
  · exact ⟨.inl (.inl b),fun _=>Fin.natAdd n o,rfl⟩
  · exact ⟨.inl (.inr b),fun _=>i,rfl⟩
  · refine ⟨.inr ((tag P.gates[j.val],r),b),inputs P j,?_⟩
    dsimp only [value,vert,mid]; rw [output_eq]; rfl

private theorem opposite (P : BooleanCorrectionIPSUniform.DAG (Fin n)) (t : Atom (n+P.gates.length) P.gates.length) : value P (.inr (t,true))=1+value P (.inr (t,false)) := by cases t with | inl i=>rfl | inr v=>rcases v with ⟨j,r⟩; rfl

def factor (o : Fin P.gates.length) (e : R (n+P.gates.length) P.gates.length) := let a (i : Fin 3):=value P (edges P o e i); naeVal (a 0) (a 1) (a 2)

theorem force_value (o : Fin P.gates.length) : factor P o (.inl ())=BooleanCorrectionIPSUniform.dagPoly P o.val := by
  change naeVal (shadow P (Fin.natAdd n o)) 0 0=_; simp only [naeVal,mul_zero,zero_mul,add_zero]; exact Fin.addCases_right o

theorem row_chart (o : Fin P.gates.length) (e : R (n+P.gates.length) P.gates.length) (ne : e≠.inl ()) : ∃k:ES,∃i:Fin 2→In P,factor P o e=row k (shadow P (i 0)) (shadow P (i 1)) := by
  rcases e with ⟨⟩|((t|v)|⟨j,r,b⟩)
  · exact (ne rfl).elim
  · obtain ⟨k,i,h⟩:=vertex_chart P o (.inr (t,false)); refine ⟨.inl (.inr k),i,?_⟩
    change naeVal (value P (.inr (t,false))) (value P (.inr (t,true))) (value P (.inr (t,true)))=_; rw [opposite,h]; rfl
  · refine ⟨.inl (.inl ()),fun _=>Fin.natAdd n o,?_⟩; change naeVal (value P v) 0 1=1; simp [naeVal,add_assoc,add_comm,add_left_comm,CharTwo.add_self_eq_zero]
  · refine ⟨.inr ((tag P.gates[j.val],r),b),inputs P j,?_⟩; by_cases h : good P.gates[j.val] r=true
    · simp [factor,edges,row,ok_tag,h,value,naeVal]
    · cases b <;> simp only [factor,edges,row,ok_tag,h,if_false,if_true,Bool.false_eq_true,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,orig,aux,value,mid,sign,sg] <;> rw [output_eq] <;> rfl

end RegularPositiveNAECore.Gadget.Raw.Chart

-- CircuitProjection
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Circuit
open Raw.Chart
open BooleanCorrectionIPSUniform.Difference (shadow)
variable {n : ℕ} (P : BooleanCorrectionIPSUniform.DAG (Fin n)) (o : Fin P.gates.length)
abbrev V0 := Raw.V (n+P.gates.length) P.gates.length
abbrev R0 := Raw.R (n+P.gates.length) P.gates.length
abbrev w := Fintype.card (V0 P)
abbrev q := Fintype.card (R0 P)
abbrev s := encodeEdges (Raw.edges P o)
theorem positive : 0<w P := Fintype.card_pos_iff.mpr ⟨Sum.inl false⟩
theorem connected : conn (s P o) := by
  intro A ha cl v; let B (v : V0 P):=A (code _ v); obtain ⟨u,hu⟩:=ha
  have all:=Raw.connected P o B ⟨(code _).symm u,by simpa [B] using hu⟩ (by
    intro e i j h; simpa [B,s,encodeEdges] using cl (code _ e) i j (by simpa [s,encodeEdges] using h))
  simpa [B] using all ((code _).symm v)
abbrev H := Projection.net (s P o) (positive P) (connected P o)
abbrev K := Edges (H P o)
abbrev L := Vertex (Projection.LV (w P) (q P))
abbrev N := Fintype.card (L P)
abbrev M := Fintype.card (K P o)
abbrev I := asInstance (H P o)
abbrev x := fun j:Fin (w P)=>Raw.value P ((code (V0 P)).symm j)
abbrev y := Projection.idxVal (q:=q P) (x P)
abbrev which := Projection.classOf (s P o) (positive P) (connected P o)
def f (e : K P o) : Poly (Fin n) := Sum.elim (Projection.rawVal (s P o) (x P)) (fun j=>1+((x P j)^2+x P j)) (which P o e)
abbrev force : Fin (q P) := code (R0 P) (.inl ())
def mark (e : K P o) : Bool := decide (which P o e=Sum.inl (force P))
abbrev p := BooleanCorrectionIPSUniform.dagPoly P o.val

theorem product_eq : aeval (y P) (regularNAEProduct (I P o))=∏e:K P o,f P o e := Projection.instance_factors ..
theorem zero (hz : BooleanCorrectionIPSUniform.BooleanZero (p P o)) : BooleanZero (regularNAEProduct (I P o)) := by
  apply Projection.zero; rintro ⟨a,h⟩; apply Raw.unsat P o hz
  refine ⟨fun v=>a (code _ v),fun e=>?_⟩; simpa [proper,s,encodeEdges] using h (code _ e)

theorem has_mark : ∃e:K P o,mark P o e=true := ⟨.inl ((0,0),.inr (force P)),by simp [mark,which,Projection.classOf]⟩
private theorem raw_value (r : Fin (q P)) : Projection.rawVal (s P o) (x P) r=Raw.Chart.factor P o ((code (R0 P)).symm r) := by simp [Projection.rawVal,s,x,encodeEdges,Raw.Chart.factor]

theorem marked (e : K P o) (h : mark P o e=true) : f P o e=p P o := by
  have h':which P o e=Sum.inl (force P):=of_decide_eq_true h
  simp only [f,h',Sum.elim_inl,raw_value,force,Equiv.symm_apply_apply,Raw.Chart.force_value]

def charted (v z : Poly (Fin n)) : Prop := ∃k:Feature,∃i:Fin 2→Raw.Chart.In P,
  v=localVal k (shadow P (i 0)) (shadow P (i 1)) ∧ z=localGap k (shadow P (i 0)) (shadow P (i 1))

include o in
theorem vertex (j : Fin (N P)) : charted P (y P j) ((y P j)^2+y P j) := by
  obtain ⟨u,hh⟩:=Projection.shadow_vertex (q:=q P) (x P) j
  change y P j=x P u ∨ y P j=1+x P u at hh
  obtain ⟨v,i,z⟩:=vertex_chart P o ((code (V0 P)).symm u); change x P u=Raw.Chart.vert v _ _ at z
  rcases hh with h|h
  · exact ⟨.inl (false,v),i,by simpa only [localVal,sg,Bool.false_eq_true,if_false] using h.trans z,by simp only [localGap,localVal,sg,Bool.false_eq_true,if_false]; rw [h,z]⟩
  · exact ⟨.inl (true,v),i,by simp only [localVal,sg,if_true]; rw [h,z],by simp only [localGap,localVal,sg,if_true]; rw [h,z]⟩

theorem unmarked (e : K P o) (no : mark P o e=false) : charted P (f P o e) (f P o e+1) := by
  cases he:which P o e with
  | inl r=>
    have ne : (code (R0 P)).symm r≠.inl () := by intro h; have rr : r=force P := (code _).symm.injective (by simpa [force] using h); simp [mark,he,rr] at no
    obtain ⟨v,i,eq⟩:=row_chart P o _ ne
    have eq' : f P o e=row v (shadow P (i 0)) (shadow P (i 1)) := by simpa only [f,he,Sum.elim_inl,raw_value] using eq
    exact ⟨.inr (.inr v),i,eq',congrArg (·+1) eq'⟩
  | inr j=>
    obtain ⟨v,i,eq⟩:=vertex_chart P o ((code (V0 P)).symm j); change x P j=Raw.Chart.vert v _ _ at eq
    have eq' : f P o e=1+((Raw.Chart.vert v (shadow P (i 0)) (shadow P (i 1)))^2+Raw.Chart.vert v (shadow P (i 0)) (shadow P (i 1))) := by simp only [f,he,Sum.elim_inr,eq]
    exact ⟨.inr (.inl v),i,eq',congrArg (·+1) eq'⟩

theorem network_size :
    let g:=P.gates.length; let a:=n+g+8*g; let v:=2+a*2; let m:=1+(a+v)+16*g; let lv:=v*(3*m+1)+v*(3*m)+4*(v*(3*m));
    N P=15*lv ∧ M P o≤15*(6*(v*(3*m))+m)+20*lv := by
  obtain ⟨vv,rr⟩:=Raw.sizes (n+P.gates.length) P.gates.length
  have e:=Projection.size (s P o) (positive P) (connected P o)
  let vertB (v m : ℕ):=v*(3*m+1)+v*(3*m)+4*(v*(3*m))
  let edgeB (v m : ℕ):=15*(6*(v*(3*m))+m)+20*vertB v m
  change N P=15*vertB (w P) (q P) ∧ M P o≤edgeB (w P) (q P) at e
  change w P=_ at vv; change q P=_ at rr
  exact ⟨e.1.trans (congrArg₂ (fun a b=>15*vertB a b) vv rr),e.2.trans_eq (congrArg₂ edgeB vv rr)⟩

end RegularPositiveNAECore.Gadget.Circuit

-- FactorFold
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget
open BooleanCorrectionIPSUniform.Difference BooleanCorrectionIPSUniform.Construction

/-- A representation of `q + p` can be combined with an independently obtained
representation of `q` to represent `p`.  The only extension cost is the
standard `rep_add` cost, and the coefficient budget is unchanged. -/
theorem rep_of_sum_and_term {β : Type*} {m : ℕ} {F : Fin m → Poly β}
    {T : BooleanCorrectionIPSUniform.DAG β} {p q : Poly β} {b : ℕ}
    (sumRep : rep F T (q + p) b) (termRep : rep F T q b) :
    ∃ U : BooleanCorrectionIPSUniform.DAG β,
      BooleanCorrectionIPSUniform.HomLift.More T U b m ∧
      rep F U p b := by
  obtain ⟨U, ext, result⟩ := rep_add sumRep termRep (le_refl b)
  refine ⟨U, ext, ?_⟩
  simpa [add_comm, add_left_comm, add_assoc, CharTwo.add_self_eq_zero] using result

open BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.HomLift

theorem rep_move {β : Type*} {m b b' : ℕ} {F : Fin m→Poly β} {p : Poly β} {T U : BaseDag β}
    (r : rep F T p b) (keep : ∀q,Has T q→Has U q) (bb : b≤b') : rep F U p b' := by
  obtain ⟨a,h,c⟩:=r; exact ⟨a,h,fun i=>⟨keep _ (c i).1,(c i).2.trans bb⟩⟩

private theorem mix_id {β : Type*} (f A t c : Poly β) : f*(A+t)+t*(f+c)=f*A+t*c := by
  calc _=f*A+t*c+(f*t+f*t) := by ring
       _=_ := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem fold_representations {β K : Type*} {m : ℕ} (F : Fin m→Poly β) (T : BaseDag β) (f : K→Poly β) (mark : K→Bool)
    (p : Poly β) (b d : ℕ) (z : Has T 0) (one : Has T 1) (hp : Has T p) (pd : p.totalDegree≤d)
    (hr : rep F T (p^2+p) b) (hf : ∀j,Has T (f j)) (fd : ∀j,(f j).totalDegree≤d)
    (localR : ∀j,rep F T (f j+(if mark j then p else 1)) b) (xs : List K) :
    ∃U : BaseDag β,U.gates.length≤T.gates.length+xs.length*(4*m) ∧ (∀a,Has T a→Has U a) ∧
      rep F U ((xs.map f).prod+(if xs.any mark then p else 1)) (b+xs.length*d) := by
  induction xs with
  | nil=>refine ⟨T,by simp,fun _ h=>h,?_⟩; simpa [CharTwo.add_self_eq_zero] using (rep_zero (F:=F) (b:=b) z)
  | cons j l ih=>
    obtain ⟨U,ul,ku,prev⟩:=ih
    let t : Poly β:=if l.any mark then p else 1
    let c : Poly β:=if mark j then p else 1
    have ht : Has U t := by unfold t; split; exact ku _ hp; exact ku _ one
    have dt : t.totalDegree≤d := by unfold t; split; exact pd; simp
    let a:=b+l.length*d
    have lb : b≤a := Nat.le_add_right ..; have lc:=rep_move (localR j) ku lb
    obtain ⟨A,e,r⟩:=rep_mix (ku _ (hf j)) ht (fd j) dt prev lc (le_refl (d+a))
    change rep F A (f j*((l.map f).prod+t)+t*(f j+c)) (d+a) at r; rw [mix_id] at r
    have deg : d+a=b+(j::l).length*d := by simp [a,Nat.succ_mul]; omega
    have count : (j::l).length*(4*m)=l.length*(4*m)+4*m := Nat.succ_mul .. 
    by_cases both : l.any mark=true ∧ mark j=true
    · have tq : t=p := by simp [t,both.1]
      have cq : c=p := by simp [c,both.2]
      rw [tq,cq,←pow_two] at r
      have rb:=rep_move hr (fun a h=>e.keep (ku a h)) (show b≤d+a by omega)
      obtain ⟨S,e2,rr⟩:=rep_add r rb (le_refl (d+a))
      refine ⟨S,?_,fun a h=>e2.keep (e.keep (ku a h)),?_⟩
      · have e1:=e.cost; have e3:=e2.cost; omega
      · rw [←deg]; simp only [List.map_cons,List.prod_cons,List.any_cons,both.1,both.2,Bool.true_or,if_true]
        have id : (f j*(List.map f l).prod+p^2)+(p^2+p)=f j*(List.map f l).prod+p := by
          rw [add_assoc,←add_assoc (p^2),CharTwo.add_self_eq_zero,zero_add]
        rwa [id] at rr
    · refine ⟨A,?_,fun a h=>e.keep (ku a h),?_⟩
      · have cost:=e.cost; omega
      · rw [←deg]; rcases h1:l.any mark with _|_ <;> rcases h2:mark j with _|_
        all_goals simp only [h1,h2,Bool.false_eq_true,if_false,if_true,t,c,one_mul,mul_one] at r
        all_goals first | exact (both ⟨h1,h2⟩).elim | simpa only [List.map_cons,List.prod_cons,List.any_cons,h1,h2,Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true] using r

theorem finite_product_representations {β K : Type*} [Fintype K] {m : ℕ} (F : Fin m→Poly β) (T : BaseDag β)
    (f : K→Poly β) (mark : K→Bool) (p : Poly β) (b d : ℕ) (z : Has T 0) (one : Has T 1) (hp : Has T p) (pd : p.totalDegree≤d)
    (hr : rep F T (p^2+p) b) (hf : ∀j,Has T (f j)) (fd : ∀j,(f j).totalDegree≤d)
    (localR : ∀j,rep F T (f j+(if mark j then p else 1)) b) (witness : ∃j,mark j=true) :
    ∃U : BaseDag β,U.gates.length≤T.gates.length+Fintype.card K*(4*m) ∧ (∀a,Has T a→Has U a) ∧
      rep F U ((∏j:K,f j)+p) (b+Fintype.card K*d) := by
  classical
  let g:=fun i:Fin (Fintype.card K)=>(Fintype.equivFin K).symm i
  obtain ⟨U,c,keep,h⟩:=fold_representations F T f mark p b d z one hp pd hr hf fd localR (List.ofFn g)
  obtain ⟨j,hj⟩:=witness
  have seen : (List.ofFn g).any mark=true := List.any_eq_true.mpr ⟨j,List.mem_ofFn.mpr ⟨Fintype.equivFin K j,by simp [g]⟩,hj⟩
  have prod : ((List.ofFn g).map f).prod=∏j:K,f j := by rw [List.map_ofFn,List.prod_ofFn]; apply Fintype.prod_equiv (Fintype.equivFin K).symm; intro _; rfl
  exact ⟨U,by simpa using c,keep,by simpa only [seen,if_true,prod,List.length_ofFn] using h⟩

end RegularPositiveNAECore.Gadget

-- CircuitTable
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Circuit
open Raw.Chart BooleanCorrectionIPSUniform.Difference BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.HomLift
abbrev BA {n : ℕ} := BooleanCorrectionIPSUniform.boolAxiom (n:=n)

private theorem collect {α β : Type*} [Fintype α] (T : BaseDag β) (cost : ℕ) (S : BaseDag β→α→Prop)
    (up : ∀{A B : BaseDag β} (i : α),S A i→(∀z,Has A z→Has B z)→S B i)
    (one : ∀i,∀A : BaseDag β,(∀z,Has T z→Has A z)→∃B : BaseDag β,B.gates.length≤A.gates.length+cost ∧ (∀z,Has A z→Has B z) ∧ S B i) :
    ∃U : BaseDag β,U.gates.length≤T.gates.length+Fintype.card α*cost ∧ (∀z,Has T z→Has U z) ∧ ∀i,S U i := by
  classical
  have aux (s : Finset α) : ∃U : BaseDag β,U.gates.length≤T.gates.length+s.card*cost ∧ (∀z,Has T z→Has U z) ∧ ∀i∈s,S U i := by
    induction s using Finset.induction_on with
    | empty=>exact ⟨T,by simp,fun _ h=>h,by simp⟩
    | @insert j s no ih=>
      obtain ⟨A,al,ka,sa⟩:=ih; obtain ⟨B,bl,kb,sb⟩:=one j A ka
      refine ⟨B,?_,fun z h=>kb z (ka z h),?_⟩
      · rw [Finset.card_insert_of_notMem no,Nat.succ_mul]; omega
      · intro i hi; rcases Finset.mem_insert.mp hi with rfl|ins; exact sb; exact up i (sa i ins) kb
  obtain ⟨U,ul,k,s⟩:=aux Finset.univ; exact ⟨U,by simpa using ul,k,fun i=>s i (Finset.mem_univ i)⟩

private theorem charts_uniform : ∃C : ℕ,0<C ∧ ∀{n} (P : BaseDag (Fin n)) (T : BaseDag (Fin n)) (v z : Poly (Fin n)) (d b : ℕ),
    charted P v z → (∀i,Has T (shadow P i)) → (∀i,(shadow P i).totalDegree≤d) → (∀i,rep BA T ((shadow P i)^2+shadow P i) b) →
    v.totalDegree≤C*d ∧ ∃U : BaseDag (Fin n),U.gates.length≤T.gates.length+C+3*n ∧ (∀q,Has T q→Has U q) ∧ Has U v ∧ rep BA U z (C*d+b) := by
  obtain ⟨a,va⟩:=finite_values (fun j:Feature=>localVal j (X 0:Gadget.P2) (X 1))
  obtain ⟨c,vc⟩:=finite_templates (fun j:Feature=>localGap j (X 0:Gadget.P2) (X 1)) gap_zero
  let M:=a+c+1; refine ⟨M,by dsimp [M]; omega,?_⟩; intro n P T v z d b h has dg ax
  obtain ⟨j,i,hv,hz⟩:=h; let x:=fun k:Fin 2=>shadow P (i k)
  have V : aeval x (localVal j (X 0:Gadget.P2) (X 1))=v := by
    rw [hv]; exact (map_val (aeval x).toRingHom j _ _).trans (by simp [x])
  have Z : aeval x (localGap j (X 0:Gadget.P2) (X 1))=z := by
    rw [hz]; exact (map_gap (aeval x).toRingHom j _ _).trans (by simp [x])
  obtain ⟨vd,A,al,ka,vh⟩:=va T j x d (fun t=>has _) (fun t=>dg _)
  obtain ⟨U,ul,ku,u⟩:=vc BA A j x d b (fun t=>ka _ (has _)) (fun t=>dg _) (fun t=>rep_move (ax (i t)) ka le_rfl)
  rw [V] at vd vh; rw [Z] at u
  refine ⟨vd.trans (Nat.mul_le_mul_right _ (by dsimp [M]; omega)),U,by dsimp [M]; omega,fun q h=>ku q (ka q h),ku _ vh,rep_move u (fun _ h=>h) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by dsimp [M]; omega)) _)⟩

abbrev dataCost (n g nv ne C : ℕ) := shadowBudget n g+(nv+ne)*(C+3*n)

theorem data_table : ∃C : ℕ,0<C ∧ ∀{n} (P : BaseDag (Fin n)) (o : Fin P.gates.length) (d : ℕ) (small : Small P d),
    let a:=C*(d+1); let b:=a+P.gates.length*(2*d);
    ∃U : BaseDag (Fin n),U.gates.length≤dataCost n P.gates.length (N P) (M P o) C ∧ Has U 0 ∧ Has U 1 ∧ Has U (p P o) ∧
      rep BA U ((p P o)^2+p P o) b ∧ (∀j,Has U (y P j) ∧ (y P j).totalDegree≤a ∧ rep BA U ((y P j)^2+y P j) b) ∧
      ∀e,Has U (f P o e) ∧ (f P o e).totalDegree≤a ∧ rep BA U (f P o e+(if mark P o e then p P o else 1)) b := by
  obtain ⟨C,cp,localdata⟩:=charts_uniform; refine ⟨C,cp,?_⟩; intro n P o d small
  let a:=C*(d+1); let B:=P.gates.length*(2*d); let b:=a+B
  have dd : d≤a := (Nat.le_succ _).trans ((by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d+1) cp) : d+1≤a)
  obtain ⟨T,tc,z,one,sh⟩:=shadow_table P d small
  let I:=Fin (N P) ⊕ K P o
  let v:I→Poly (Fin n):=Sum.elim (y P) (f P o)
  let gap:I→Poly (Fin n):=Sum.elim (fun j=>(y P j)^2+y P j) (fun e=>f P o e+(if mark P o e then p P o else 1))
  have output : shadow P (Fin.natAdd n o)=p P o := Fin.addCases_right o
  have sp:=sh (Fin.natAdd n o); rw [output] at sp
  let S (U : BaseDag (Fin n)) (j : I):=Has U (v j) ∧ (v j).totalDegree≤a ∧ rep BA U (gap j) b
  have localBuild (j : I) (A : BaseDag (Fin n)) (keep : ∀q,Has T q→Has A q) : ∃U : BaseDag (Fin n),U.gates.length≤A.gates.length+(C+3*n) ∧ (∀q,Has A q→Has U q) ∧ S U j := by
    have build (v z : Poly (Fin n)) (ch : charted P v z) := localdata P A v z (d+1) B ch (fun i=>keep _ (sh i).1) (shadow_degree P small) (fun i=>rep_move (sh i).2.2 keep le_rfl)
    rcases j with i|e
    · obtain ⟨deg,U,c,k,h,r⟩:=build _ _ (vertex P o i); exact ⟨U,by omega,k,h,deg,r⟩
    · cases he:mark P o e with
      | false=>obtain ⟨dg,U,c,k,h,r⟩:=build _ _ (unmarked P o e he); exact ⟨U,by omega,k,h,dg,by simpa [gap,he] using r⟩
      | true=>have same:=marked P o e he; refine ⟨A,by omega,fun _ h=>h,?_,?_,?_⟩
              · change Has A (f P o e); rw [same]; exact keep _ sp.1
              · change (f P o e).totalDegree≤a; rw [same]; exact (small _ o.isLt).trans dd
              · simpa [gap,he,same,CharTwo.add_self_eq_zero] using (rep_zero (F:=BA) (b:=b) (keep _ z))
  obtain ⟨U,ul,k,all⟩:=collect T (C+3*n) S (fun i h keep=>⟨keep _ h.1,h.2.1,rep_move h.2.2 keep le_rfl⟩) localBuild
  refine ⟨U,?_,k _ z,k _ one,k _ sp.1,rep_move sp.2.2 k (Nat.le_add_left ..),fun i=>all (.inl i),fun e=>all (.inr e)⟩
  change U.gates.length≤shadowBudget n P.gates.length+(N P+M P o)*(C+3*n); simpa only [I,Fintype.card_sum,Fintype.card_fin] using ul.trans (Nat.add_le_add_right tc _)

end RegularPositiveNAECore.Gadget.Circuit

-- RegularPullback
noncomputable section
set_option maxHeartbeats 1000000
open MvPolynomial

namespace RegularPositiveNAECore.Pullback

/-- Compile one selected regular-NAE output at its own degree bound, then substitute the
input vector.  The circuit cost is charged per selected output, not against the
possibly much larger degrees of intermediate gates in the original DAG. -/
theorem substituted_output
    {N n : ℕ} (Q : RegularPositiveNAECore.DAG (Fin N))
    (houtputs : Q.outputs.length = N) (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e i : ℕ)
    (hi : i < N)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e) :
    ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
      BooleanCorrectionIPSUniform.HomLift.More T U (e * d)
        (1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)) ∧
      BooleanCorrectionIPSUniform.Construction.Expr.Has U
        (MvPolynomial.aeval x ((RegularPositiveNAECore.dagOutputsPoly Q).getD i 0)) := by
  let P := RegularPositiveNAECore.GeneralCoreTransfer.toBase Q
  let o := Q.outputs.getD i 0
  have hout : i < Q.outputs.length := by simpa [houtputs] using hi
  have hget : (RegularPositiveNAECore.dagOutputsPoly Q).getD i 0 =
      RegularPositiveNAECore.dagPoly Q o := by
    simp [RegularPositiveNAECore.dagOutputsPoly, o,
      List.getD, List.getElem?_eq_getElem hout]
  have hp : (BooleanCorrectionIPSUniform.dagPoly P o).totalDegree ≤ e := by
    rw [RegularPositiveNAECore.GeneralCoreTransfer.poly_preserve]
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
      simp [P, RegularPositiveNAECore.GeneralCoreTransfer.toBase]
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
      RegularPositiveNAECore.GeneralCoreTransfer.poly_preserve,
      ← hget] at hvalue
    exact hvalue

/-- Compile and substitute every declared output.  The bound is linear in the
number of selected outputs, including the empty-output case. -/
theorem substituted_outputs
    {N n : ℕ} (Q : RegularPositiveNAECore.DAG (Fin N))
    (houtputs : Q.outputs.length = N) (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e : ℕ)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e) :
    ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
      BooleanCorrectionIPSUniform.HomLift.More T U (e * d)
        (N * (1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2))) ∧
      ∀ j : Fin N,
        BooleanCorrectionIPSUniform.Construction.Expr.Has U
          (MvPolynomial.aeval x
            ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0)) := by
  let oneCost := 1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)
  have go (k : ℕ) (hk : k ≤ N) :
      ∃ U : BooleanCorrectionIPSUniform.DAG (Fin n),
        BooleanCorrectionIPSUniform.HomLift.More T U (e * d) (k * oneCost) ∧
        ∀ j : Fin N, j.val < k →
          BooleanCorrectionIPSUniform.Construction.Expr.Has U
            (MvPolynomial.aeval x
              ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0)) := by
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

/-- Pull a regular-NAE correction identity back through a bounded vector map.  The
coefficient degree budget is the input budget plus the substituted-output
degree, while the gate budget is explicit and polynomial in the source size. -/
theorem correction_pullback
    {N n : ℕ} (v : Poly (Fin N))
    (Q : RegularPositiveNAECore.DAG (Fin N))
    (houtputs : Q.outputs.length = N)
    (hid : RegularPositiveNAECore.CorrectionIdentity v Q)
    (x : Fin N → Poly (Fin n))
    (T : BooleanCorrectionIPSUniform.DAG (Fin n))
    (d e b : ℕ)
    (hzero : BooleanCorrectionIPSUniform.Construction.Expr.Has T 0)
    (hxdeg : ∀ j, (x j).totalDegree ≤ d)
    (hxhas : ∀ j, BooleanCorrectionIPSUniform.Construction.Expr.Has T (x j))
    (hdegree : ∀ j : Fin N,
      ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0).totalDegree ≤ e)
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
      ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0)
  let cap := b + e * d
  let oneCost := 1 + Q.gates.length * ((e + 1) * (2 * e + 3)) + (e + 2)
  obtain ⟨T₀, initial, outHas⟩ :=
    substituted_outputs Q houtputs x T d e hxdeg hxhas hdegree
  have outDegree (j : Fin N) : (F j).totalDegree ≤ e * d := by
    dsimp [F]
    exact (BooleanCorrectionIPSUniform.Difference.totalDegree_aeval_le_mul
      x d hxdeg ((RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0)).trans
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
        (RegularPositiveNAECore.dagOutputsPoly Q).getD j.val 0 at hid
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

end RegularPositiveNAECore.Pullback

-- RegularRecovery
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Circuit
open BooleanCorrectionIPSUniform.HomLift BooleanCorrectionIPSUniform.Construction.Expr BooleanCorrectionIPSUniform.Difference

def pullCost (nv n e : ℕ):=nv*(1+e*((e+1)*(2*e+3))+(e+2))+nv*(2*n)
def nodeCost (n g nv ne C e : ℕ):=dataCost n g nv ne C+ne*(4*n)+pullCost nv n e+n
def degCost (g ne d C e : ℕ):=let a:=C*(d+1); a+g*(2*d)+ne*a+e*a

private theorem select {n b : ℕ} {v : Poly (Fin n)} {T : BaseDag (Fin n)} (r : rep BA T v b) :
    ∃Q : BaseDag (Fin n),Q.outputs.length=n ∧ v=∑i:Fin n,BA i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 ∧
      (∀i:Fin n,((BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0).totalDegree≤b) ∧ Q.gates.length=T.gates.length := by
  obtain ⟨f,h,hf⟩:=r; let ix (i : Fin n):=Classical.choose (hf i).1
  have spec (i : Fin n) : ix i<T.gates.length ∧ BooleanCorrectionIPSUniform.dagPoly T (ix i)=f i := Classical.choose_spec (hf i).1
  let Q : BaseDag (Fin n):={T with outputs:=List.ofFn ix,outputsValid:=by intro k hk; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hk; exact (spec i).1}
  have get (i : Fin n) : (BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0=f i := by
    change ((List.ofFn ix).map (BooleanCorrectionIPSUniform.dagPoly T)).getD i.val 0=f i
    rw [List.map_ofFn]; simpa [List.getD,List.getElem?_ofFn,i.isLt] using (spec i).2
  exact ⟨Q,by simp [Q],by simpa only [get] using h,fun i=>get i ▸ (hf i).2,rfl⟩

theorem recovery : ∃C : ℕ,∀{n} (P : BaseDag (Fin n)) (o : Fin P.gates.length) (d : ℕ), Small P d →
    ∀ (Q : DAG (Fin (N P))) (e : ℕ),Q.outputs.length=N P → CorrectionIdentity (regularNAEProduct (I P o)) Q → dagEncodingBits Q Fin.val≤e →
    (∀j:Fin (N P),((dagOutputsPoly Q).getD j.val 0).totalDegree≤e) →
    ∃S : BaseDag (Fin n),S.outputs.length=n ∧ BooleanCorrectionIPSUniform.CorrectionIdentity P o.val S ∧
      (∀j:Fin n,((BooleanCorrectionIPSUniform.dagOutputsPoly S).getD j.val 0).totalDegree≤degCost P.gates.length (M P o) d C e) ∧ S.gates.length≤nodeCost n P.gates.length (N P) (M P o) C e := by
  obtain ⟨C,cp,table⟩:=data_table; refine ⟨C,?_⟩; intro n P o d small Q e ql id enc deg
  let a:=C*(d+1); let b:=a+P.gates.length*(2*d)
  have pd : (p P o).totalDegree≤a := (small _ o.isLt).trans ((Nat.le_succ d).trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d+1) cp))
  obtain ⟨T,tc,z,one,hp,hr,vs,fs⟩:=table P o d small
  obtain ⟨A,ac,ka,delta⟩:=finite_product_representations BA T (f P o) (mark P o) (p P o) b a z one hp pd hr (fun j=>(fs j).1) (fun j=>(fs j).2.1) (fun j=>(fs j).2.2) (has_mark P o)
  obtain ⟨U,uc,ku,res⟩:=Pullback.correction_pullback _ Q ql id (y P) A a e b (ka _ z) (fun j=>(vs j).2.1) (fun j=>ka _ (vs j).1) deg (fun j=>rep_move (vs j).2.2 ka le_rfl)
  rw [product_eq] at res
  let cap:=degCost P.gates.length (M P o) d C e
  have c1 : b+M P o*a≤cap := Nat.le_add_right ..
  have c2 : b+e*a≤cap := by change b+e*a≤b+M P o*a+e*a; omega
  obtain ⟨V,ev,finalR⟩:=rep_of_sum_and_term (rep_move delta ku c1) (rep_move res (fun _ h=>h) c2)
  obtain ⟨S,sl,sid,sd,sg⟩:=select finalR
  refine ⟨S,sl,sid,sd,?_⟩; have last:=ev.cost
  have gq : Q.gates.length≤e := by unfold dagEncodingBits at enc; omega
  have bound : N P*(1+Q.gates.length*((e+1)*(2*e+3))+(e+2))+N P*(2*n)≤pullCost (N P) n e := by unfold pullCost; gcongr
  have uw:=uc.trans (Nat.add_le_add_left bound _); change A.gates.length≤T.gates.length+M P o*(4*n) at ac
  change S.gates.length≤dataCost n P.gates.length (N P) (M P o) C+M P o*(4*n)+pullCost (N P) n e+n; omega

end RegularPositiveNAECore.Gadget.Circuit

-- GeneralToNAE
noncomputable section
namespace RegularPositiveNAECore.GeneralCoreTransfer
open BooleanCorrectionIPSUniform.Construction

def edgeTree {n : ℕ} (a b c : Fin n) : Expr (Fin n) :=
  .add (.add (.add (.add (.add (.input a) (.input b)) (.input c)) (.mul (.input a) (.input b))) (.mul (.input a) (.input c))) (.mul (.input b) (.input c))
private def tree {n m : ℕ} (H : R4Instance n m) : List (Fin m)→Expr (Fin n)
  | []=>.one | j::l=>.mul (edgeTree (H.edge j 0) (H.edge j 1) (H.edge j 2)) (tree H l)
private theorem opens {n m : ℕ} (H : R4Instance n m) (js : List (Fin m)) : (tree H js).poly=(js.map (fun j=>naeFactor (H.edge j 0) (H.edge j 1) (H.edge j 2))).prod := by
  induction js with | nil=>rfl | cons j js ih=>simp [tree,edgeTree,Expr.poly,ih,naeFactor]
private theorem length {n m : ℕ} (H : R4Instance n m) (js : List (Fin m)) : (tree H js).size=1+18*js.length := by
  induction js with | nil=>rfl | cons j js ih=>simp only [tree,edgeTree,Expr.size,List.length_cons,ih]; omega

theorem general_to_nae : UniformBooleanCorrectionExact→UniformRegularNAECorrection := by
  intro h; obtain ⟨k,c,h⟩:=correction_iff.mp h
  let x:=Bound.X; let g:=(Bound.num 1).plus ((Bound.num 18).times x)
  let enc:=((x.plus ((Bound.num 2).times g)).plus (Bound.num 4)).power 2
  let z:=((((x.plus enc).plus x).plus (Bound.num 1)).power k).times (Bound.num c)
  refine ⟨z.k,z.c,?_⟩; intro n m H hz
  let B:=instanceEncodingBits n m+(regularNAEProduct H).totalDegree+1
  have hn : n≤B := by dsimp [B,instanceEncodingBits]; omega
  have hm : m≤B := by dsimp [B,instanceEncodingBits]; omega
  have hd : (regularNAEProduct H).totalDegree≤B := by dsimp [B]; omega
  have hb : 1≤B := by dsimp [B]; omega
  let js:=List.ofFn (fun j : Fin m=>j)
  obtain ⟨P,o,ho,hp,lg,out⟩:=Expr.compile (tree H js)
  have pe : BooleanCorrectionIPSUniform.dagPoly P o=regularNAEProduct H := by rw [hp,opens]; simp [js,List.map_ofFn,List.prod_ofFn,regularNAEProduct]
  have gbound : P.gates.length≤g.f B := by rw [lg,length]; change 1+18*js.length≤1+18*B; simp [js]; omega
  have e : BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val≤enc.f B := by
    apply (encoding_bound P Fin.val n (fun i=>i.isLt.le)).trans; rw [out]; change (n+2*P.gates.length+1+3)^2≤(B+2*g.f B+4)^2; exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨Q,ql,eq,dq,cq⟩:=h n P o ho (pe ▸ hz)
  have major : (n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+(BooleanCorrectionIPSUniform.dagPoly P o).totalDegree+1)^k*c≤z.f B := by
    rw [pe]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+(regularNAEProduct H).totalDegree+1≤B+enc.f B+B+1 by omega) k)
  refine ⟨fromBase Q,ql,?_,?_,?_⟩
  · change BooleanCorrectionIPSUniform.dagPoly P o=∑i,BooleanCorrectionIPSUniform.boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly Q).getD i.val 0 at eq
    change regularNAEProduct H=∑i,boolAxiom i*(dagOutputsPoly (fromBase Q)).getD i.val 0; rw [from_outs]; rwa [pe] at eq
  · intro i; rw [from_outs]; exact (dq i).trans (major.trans (z.ok B hb))
  · rw [from_cost]; exact cq.trans (major.trans (z.ok B hb))

end RegularPositiveNAECore.GeneralCoreTransfer

-- RegularEquivalence
noncomputable section
open MvPolynomial
namespace RegularPositiveNAECore.Gadget.Circuit
open BooleanCorrectionIPSUniform.HomLift BooleanCorrectionIPSUniform.Construction
local instance bn (n : ℕ) : OfNat Bound n := ⟨Bound.num n⟩
local instance : Add Bound := ⟨Bound.plus⟩
local instance : Mul Bound := ⟨Bound.times⟩
local instance : Pow Bound ℕ := ⟨Bound.power⟩

private theorem deg_product {v m : ℕ} (J : R4Instance v m) : (regularNAEProduct J).totalDegree≤2*m := by
  have dx (i : Fin v) : (X i:Poly (Fin v)).totalDegree≤1 := by simp
  have d2 (i j : Fin v) : ((X i:Poly (Fin v))*X j).totalDegree≤2 := (totalDegree_mul _ _).trans (Nat.add_le_add (dx _) (dx _))
  have e (j : Fin m) : (naeFactor (J.edge j 0) (J.edge j 1) (J.edge j 2)).totalDegree≤2 := by
    have sum {p q : Poly (Fin v)} (hp : p.totalDegree≤2) (hq : q.totalDegree≤2) : (p+q).totalDegree≤2 := (totalDegree_add _ _).trans (max_le hp hq)
    have leaf (i : Fin v) : (X i:Poly (Fin v)).totalDegree≤2 := (dx i).trans (by decide)
    exact sum (sum (sum (sum (sum (leaf _) (leaf _)) (leaf _)) (d2 ..)) (d2 ..)) (d2 ..)
  have aux (s : Finset (Fin m)) : (∏j∈s,naeFactor (J.edge j 0) (J.edge j 1) (J.edge j 2)).totalDegree≤2*s.card := by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert j s no ih=>rw [Finset.prod_insert no,Finset.card_insert_of_notMem no,Nat.mul_succ]; exact (totalDegree_mul _ _).trans (by have:=Nat.add_le_add (e j) ih; omega)
  simpa only [regularNAEProduct,Finset.card_fin] using aux Finset.univ

private abbrev vertSize (v m : ℕ) := v*(3*m+1)+v*(3*m)+4*(v*(3*m))

set_option maxHeartbeats 1200000 in
theorem nae_to_general : UniformRegularNAECorrection→UniformBooleanCorrectionExact := by
  rintro ⟨k,c,reg⟩; obtain ⟨C,recov⟩:=recovery; apply GeneralCoreTransfer.correction_iff.mpr
  let x:=Bound.X; let g:Bound:=1+x*((x+1)*(2*x+3))+(x+2)
  let w0:Bound:=x+g+8*g; let w:Bound:=2+w0*2; let q:Bound:=1+(w0+w)+16*g
  let s0:Bound:=w*(3*q+1)+w*(3*q)+4*(w*(3*q)); let nv:Bound:=15*s0; let ne:Bound:=15*(6*(w*(3*q))+q)+20*s0
  let size:Bound:=nv+ne+3*ne*(nv+2)+2*ne+1; let e:Bound:=size^k*Bound.num c
  let a:Bound:=(Bound.num C)*(x+1); let b:Bound:=a+g*(2*x)
  let deg:Bound:=b+ne*a+e*a
  let sh:Bound:=g+2+g+g*(x*3)+x+(x+g)*2
  let table:Bound:=sh+(nv+ne)*(Bound.num C+3*x)
  let pull:Bound:=nv*(1+e*((e+1)*(2*e+3))+(e+2))+nv*(2*x)
  let nodes:Bound:=table+ne*(4*x)+pull+x; let bits:Bound:=(x+2*nodes+x+3)^(2:ℕ); let cap:=deg+bits
  refine ⟨cap.k,cap.c,?_⟩; intro n P o _ hz
  let d:=(BooleanCorrectionIPSUniform.dagPoly P o).totalDegree; let B:=n+BooleanCorrectionIPSUniform.dagEncodingBits P Fin.val+d+1
  have pos : 1≤B := by dsimp [B]; omega
  have hn : n≤B := by dsimp [B]; omega
  have hd : d≤B := by dsimp [B]; omega
  have pg : P.gates.length≤B := (gates_le_bits P Fin.val).trans (by dsimp [B]; omega)
  obtain ⟨R,u,hu,_,same,sm,gl⟩:=bounded_circuit P o d le_rfl
  let i : Fin R.gates.length:=⟨u,R.outputsValid u hu⟩
  have hg : R.gates.length≤g.f B := by apply gl.trans; change _≤1+B*((B+1)*(2*B+3))+(B+2); gcongr
  let w' := 2+(n+R.gates.length+8*R.gates.length)*2; let q' := 1+(n+R.gates.length+8*R.gates.length+w')+16*R.gates.length
  have hw0 : n+R.gates.length+8*R.gates.length≤w0.f B := by change _≤B+g.f B+8*g.f B; gcongr
  have hw : w'≤w.f B := by change 2+_*2≤2+w0.f B*2; gcongr
  have hq : q'≤q.f B := by change 1+(_+w')+16*R.gates.length≤1+(w0.f B+w.f B)+16*g.f B; gcongr
  have hs : vertSize w' q'≤s0.f B := by change w'*(3*q'+1)+w'*(3*q')+4*(w'*(3*q'))≤w.f B*(3*q.f B+1)+w.f B*(3*q.f B)+4*(w.f B*(3*q.f B)); gcongr
  obtain ⟨vn,en⟩:=network_size R i
  have hv : N R≤nv.f B := by apply vn.le.trans; change 15*vertSize w' q'≤15*s0.f B; gcongr
  have he : M R i≤ne.f B := by apply en.trans; change 15*(6*(w'*(3*q'))+q')+20*vertSize w' q'≤15*(6*(w.f B*(3*q.f B))+q.f B)+20*s0.f B; gcongr
  let J:=I R i; let E:=(instanceEncodingBits (N R) (M R i)+(regularNAEProduct J).totalDegree+1)^k*c
  have label : (N R+1).log2+1≤nv.f B+2 := by have:=Nat.log2_le_self (N R+1); omega
  have eb : E≤e.f B := by
    apply Nat.mul_le_mul_right; apply Nat.pow_le_pow_left
    have hd':=(deg_product J).trans (Nat.mul_le_mul_left 2 he)
    change N R+M R i+3*(M R i)*((N R+1).log2+1)+(regularNAEProduct J).totalDegree+1≤nv.f B+ne.f B+3*ne.f B*(nv.f B+2)+2*ne.f B+1; gcongr
  have rz : BooleanCorrectionIPSUniform.BooleanZero (p R i) := by change BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly R u); rwa [same]
  obtain ⟨Q,ql,id,dq,enc⟩:=reg _ _ J (zero R i rz)
  obtain ⟨S,sl,identity,ds,sg⟩:=recov R i d sm Q E ql id enc dq
  have ha : C*(d+1)≤a.f B := by change _≤C*(B+1); gcongr
  have hb : C*(d+1)+R.gates.length*(2*d)≤b.f B := by change _≤a.f B+g.f B*(2*B); gcongr
  have degrees : degCost R.gates.length (M R i) d C E≤deg.f B := Nat.add_le_add (Nat.add_le_add hb (Nat.mul_le_mul he ha)) (Nat.mul_le_mul eb ha)
  have t0 : BooleanCorrectionIPSUniform.Difference.shadowBudget n R.gates.length≤sh.f B := by unfold BooleanCorrectionIPSUniform.Difference.shadowBudget; change _≤g.f B+2+g.f B+g.f B*(B*3)+B+(B+g.f B)*2; gcongr
  have t : dataCost n R.gates.length (N R) (M R i) C≤table.f B := by unfold dataCost; change _≤sh.f B+(nv.f B+ne.f B)*(C+3*B); gcongr
  have pnodes : pullCost (N R) n E≤pull.f B := by unfold pullCost; change _≤nv.f B*(1+e.f B*((e.f B+1)*(2*e.f B+3))+(e.f B+2))+nv.f B*(2*B); gcongr
  have sn : S.gates.length≤nodes.f B := by apply sg.trans; unfold nodeCost; change _≤table.f B+ne.f B*(4*B)+pull.f B+B; gcongr
  have bs : BooleanCorrectionIPSUniform.dagEncodingBits S Fin.val≤bits.f B := by apply (encoding_bound S Fin.val n (fun j=>j.isLt.le)).trans; rw [sl]; change _≤(B+2*nodes.f B+B+3)^2; gcongr
  refine ⟨S,sl,?_,fun j=>(ds j).trans (degrees.trans ((Nat.le_add_right ..).trans (cap.ok B pos))),bs.trans ((Nat.le_add_left ..).trans (cap.ok B pos))⟩
  change BooleanCorrectionIPSUniform.dagPoly R u=_ at identity; rwa [same] at identity

end RegularPositiveNAECore.Gadget.Circuit

theorem RegularPositiveNAECore.regular_positive_nae_factor_core : RegularPositiveNAECore.RegularPositiveNAEFactorCore :=
  ⟨RegularPositiveNAECore.GeneralCoreTransfer.shared_equivalence,RegularPositiveNAECore.GeneralCoreTransfer.general_to_nae,RegularPositiveNAECore.Gadget.Circuit.nae_to_general⟩

-- ScalarIncidence
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four.Down
variable {n m : ℕ} (H : RegularPositiveNAECore.R4Instance n m)
def trip (j : Fin m) : Edge n := (H.edge j 0,H.edge j 1,H.edge j 2)
def edgeList := List.ofFn (trip H)
private theorem same_vertices (j : Fin m) : edgeVertices (trip H j)=RegularPositiveNAECore.edgeVars H.edge j := by
  unfold edgeVertices trip RegularPositiveNAECore.edgeVars; ext v; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (rfl|rfl|rfl); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
private theorem occurs (v : Fin n) (j : Fin m) : incident v (trip H j) ↔ v∈RegularPositiveNAECore.edgeVars H.edge j := by simp [←same_vertices,incident,edgeVertices]
private theorem card3 (j : Fin m) : (RegularPositiveNAECore.edgeVars H.edge j).card=3 := by simp [RegularPositiveNAECore.edgeVars,Finset.card_image_of_injective _ (H.edgeInjective j)]
private theorem inj : Function.Injective (trip H) := by
  intro i j e; apply H.edgeSetInjective; rw [←same_vertices,←same_vertices,e]

theorem admissible : Admissible (edgeList H) := by
  classical
  have mem (e : Edge n) : e∈edgeList H ↔ ∃j,e=trip H j := by simp [edgeList,List.mem_ofFn,eq_comm]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_ofFn.mpr (inj H)
  · intro e e_in f f_in eq; obtain ⟨j,rfl⟩:=(mem _).mp e_in; obtain ⟨k,rfl⟩:=(mem _).mp f_in
    rw [same_vertices,same_vertices] at eq; rw [H.edgeSetInjective _ _ eq]
  · have cnt : ∑v:Fin n,(∑j:Fin m,if v∈RegularPositiveNAECore.edgeVars H.edge j then 1 else 0 : ℕ)=n*4 := by
      apply Eq.trans _ (show (∑_:Fin n,4)=n*4 by simp); apply Finset.sum_congr rfl; intro v _; simpa only [Finset.card_filter] using H.fourRegular v
    rw [Finset.sum_comm] at cnt
    have per (j : Fin m) : (∑v:Fin n,if v∈RegularPositiveNAECore.edgeVars H.edge j then 1 else 0 : ℕ)=3 := by simpa using card3 H j
    simp_rw [per] at cnt; simpa [edgeList,Nat.mul_comm] using cnt.symm
  · intro e he; obtain ⟨j,rfl⟩:=(mem _).mp he; rw [same_vertices]; exact card3 H j
  · intro e he f hf ne; obtain ⟨j,rfl⟩:=(mem _).mp he; obtain ⟨k,rfl⟩:=(mem _).mp hf; rw [same_vertices,same_vertices]; exact H.linear j k (fun h=>ne (h ▸ rfl))
  · intro v; change ((List.ofFn (trip H)).filter (fun e=>decide (incident v e))).length=4
    let xs:=(edgeList H).filter (fun e=>decide (incident v e))
    let ids:=Finset.univ.filter (fun j:Fin m=>v∈RegularPositiveNAECore.edgeVars H.edge j)
    have nd : xs.Nodup := (List.nodup_ofFn.mpr (inj H)).filter _
    have eq : xs.toFinset=ids.image (trip H) := by
      ext e; simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem,Finset.mem_image,ids,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨j,rfl⟩,hv⟩; exact ⟨j,(occurs H v j).mp hv,rfl⟩
      · rintro ⟨j,hv,rfl⟩; exact ⟨⟨j,rfl⟩,(occurs H v j).mpr hv⟩
    change xs.length=4; rw [←List.toFinset_card_of_nodup nd,eq,Finset.card_image_of_injective _ (inj H)]; exact H.fourRegular v
  · intro a b; let E:=edgeList H; let S:=Finset.univ.filter (fun u=>Relation.ReflTransGen (adjacent E) a u)
    have iff' (u : Fin n) : u∈S ↔ Relation.ReflTransGen (adjacent E) a u := by simp [S]
    by_contra no; have notall : S≠Finset.univ := by intro eq; apply no; apply (iff' b).mp; rw [eq]; simp
    obtain ⟨u,hu,v,hv,j,ju,jv⟩:=H.connected S ⟨a,(iff' a).mpr .refl⟩ notall
    exact hv ((iff' v).mpr ((iff' u).mp hu |>.tail ⟨trip H j,(mem _).mpr ⟨j,rfl⟩,(occurs H u j).mpr ju,(occurs H v j).mpr jv⟩))

theorem scalar_product : naeProd (edgeList H)=RegularPositiveNAECore.regularNAEProduct H := by simp [naeProd,edgeList,List.map_ofFn,List.prod_ofFn,RegularPositiveNAECore.regularNAEProduct,nae,trip,RegularPositiveNAECore.naeFactor,Function.comp_def]
theorem field_zero (hz : RegularPositiveNAECore.BooleanZero (RegularPositiveNAECore.regularNAEProduct H)) : BooleanZero (product (edgeList H)) := by
  intro a; rw [product_zero_at]; obtain ⟨e,h⟩:= (RegularPositiveNAECore.booleanZero_regularNAEProduct_iff_no_nae_coloring H).mp hz a
  exact ⟨trip H e,List.mem_ofFn.mpr ⟨e,rfl⟩,h⟩

theorem bits_of_edges : edgeEncodingBits (edgeList H)≤n+m+m*(3*n+3) := by
  let wt (e:Edge n):=e.1.val+e.2.1.val+e.2.2.val+3
  have bound (e : Edge n) (_ : e∈edgeList H) : wt e≤3*n+3 := by dsimp [wt]; have:=e.1.isLt; have:=e.2.1.isLt; have:=e.2.2.isLt; omega
  have h:=BooleanCorrectionIPSUniform.Construction.weight_bound wt (edgeList H) _ bound
  have length : (edgeList H).length=m := List.length_ofFn
  unfold edgeEncodingBits; simp only [Nat.add_assoc,BooleanCorrectionIPSUniform.Construction.fold_weight,Nat.zero_add,length]; rw [length] at h
  apply Nat.add_le_add_left; apply Nat.add_le_add_left; simpa only [wt,Nat.add_assoc] using h

end ExtensionLinearFactorIPSCore.Four.Down

-- ScalarCertificate
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four.Down
open BooleanCorrectionIPSUniform.Construction BooleanCorrectionIPSUniform.Construction.Expr
variable {n : ℕ}

def gates (n m e : ℕ):=2+12*m+2+7*e+m*(53+n*3)+1+4*n

theorem scalar_dag (l : List (Edge n)) (Q : DAG n) (e : ℕ) (identity : CorrectionIdentity l Q) (bits : dagEncodingBits Q≤e) (deg : ∀i:Fin n,pdegree ((dagOutputs Q).getD i.val pzero)≤e) :
    ∃S : BD n,S.outputs.length=n ∧ naeProd l=∑i:Fin n,boolAxiom i*(BooleanCorrectionIPSUniform.dagOutputsPoly S).getD i.val 0 ∧
      (∀i:Fin n,((BooleanCorrectionIPSUniform.dagOutputsPoly S).getD i.val 0).totalDegree≤e+2*l.length) ∧ S.gates.length≤gates n l.length e := by
  let p:=product l
  obtain ⟨T,i,hi,j,hj,ip,jp,tc,_⟩:=product_coordinates n l
  have A : Has T p.one:=⟨i,T.outputsValid i hi,ip⟩; have B : Has T p.omega:=⟨j,T.outputsValid j hj,jp⟩
  obtain ⟨V,z,hz⟩:=emit T .zero trivial; change Has V 0 at hz
  obtain ⟨W,u,one⟩:=emit V .one trivial; change Has W 1 at one
  obtain ⟨D,dl,kd,coordinate⟩:=compile Q identity.1 W (u.keep hz) one
  obtain ⟨N,nl,kn,_,nc⟩:=norm_table l D (kd _ (u.keep hz)) (kd _ one)
  have p1:=kn _ (kd _ (u.keep (z.keep A))); have p2:=kn _ (kd _ (u.keep (z.keep B)))
  obtain ⟨Y,y,ps⟩:=add_nodes p1 p2
  let val (i:Fin n):=scalarCoefficient Q p.one p.omega i+normCorrection l i
  obtain ⟨U,ul,_,outputs⟩:=vector Y 4 val (by
    intro i C keep
    obtain ⟨E,a,xa⟩:=mul_nodes (keep _ (y.keep (kn _ (coordinate i).1))) (keep _ ps)
    obtain ⟨F,b,xb⟩:=mul_nodes (a.keep (keep _ (y.keep (kn _ (coordinate i).2)))) (a.keep (keep _ (y.keep p2)))
    obtain ⟨G,c,h⟩:=add_nodes (b.keep xa) xb
    obtain ⟨O,d,out⟩:=add_nodes h (c.keep (b.keep (a.keep (keep _ (y.keep (nc i))))))
    have ext:=((a.trans b).trans c).trans d; exact ⟨O,ext.length.le,fun _ h=>ext.keep h,out⟩)
  have coeffs : naeProd l = ∑i:Fin n,boolAxiom i*val i:=nae_product_correction l Q identity.2.1 identity.2.2
  have dp:=product_deg l; have d1 : p.one.totalDegree≤l.length:=(le_max_left ..).trans dp; have d2 : p.omega.totalDegree≤l.length:=(le_max_right ..).trans dp
  have dv (i : Fin n) : (val i).totalDegree≤e+2*l.length := by
    have first : (descentA Q i*p.one+descentA Q i*p.omega).totalDegree≤e+l.length := (totalDegree_add _ _).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add ((le_max_left ..).trans (deg i)) d1)) ((totalDegree_mul ..).trans (Nat.add_le_add ((le_max_left ..).trans (deg i)) d2)))
    have second : (descentB Q i*p.omega).totalDegree≤e+l.length := (totalDegree_mul ..).trans (Nat.add_le_add ((le_max_right ..).trans (deg i)) d2)
    have co : (scalarCoefficient Q p.one p.omega i).totalDegree≤e+l.length := by unfold scalarCoefficient; rw [mul_add]; exact (totalDegree_add ..).trans (max_le first second)
    exact (totalDegree_add ..).trans (max_le (co.trans (by omega)) (((norm_degs l).2 i).trans (by omega)))
  let ix (i:Fin n):=Classical.choose (outputs i); have spec (i:Fin n) : ix i<U.gates.length ∧ BooleanCorrectionIPSUniform.dagPoly U (ix i)=val i := Classical.choose_spec (outputs i)
  let S : BD n:={U with outputs:=List.ofFn ix,outputsValid:=by intro k hk; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hk; exact (spec i).1}
  have get (i:Fin n) : (BooleanCorrectionIPSUniform.dagOutputsPoly S).getD i.val 0=val i := by change ((List.ofFn ix).map (BooleanCorrectionIPSUniform.dagPoly U)).getD i.val 0=val i; rw [List.map_ofFn]; simpa [List.getD,List.getElem?_ofFn,i.isLt] using (spec i).2
  refine ⟨S,by simp [S],by simpa only [get] using coeffs,fun i=>get i ▸ dv i,?_⟩
  have gq : Q.gates.length≤e := by unfold dagEncodingBits at bits; omega
  have zv:=z.length; have uv:=u.length; have yv:=y.length; rw [Fintype.card_fin] at ul
  change U.gates.length≤2+12*l.length+2+7*e+l.length*(53+n*3)+1+4*n; omega

end ExtensionLinearFactorIPSCore.Four.Down

-- F4DAGCombine
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four
variable {n : ℕ}

private def ok (k : ℕ) : Gate n → Prop | .add i j | .mul i j => i<k ∧ j<k | _=>True
private def push (T : DAG n) (g : Gate n) (h : ok T.gates.length g) : DAG n :=
 ⟨T.gates++[g],[],by
    intro k hk; by_cases h' : k<T.gates.length
    · rw [List.getElem?_append_left h']; exact T.referencesEarlier k h'
    · simp only [List.length_append,List.length_singleton] at hk
      have he : k=T.gates.length := by omega
      subst k; rw [List.getElem?_concat_length]; cases g <;> exact h,by simp⟩

private theorem val_len (T : DAG n) : (dagValues T).length=T.gates.length := by
  have go (gs : List (Gate n)) (vs : List (F4Poly n)) : (gs.foldl (fun s e=>s++[gateValue s e]) vs).length=vs.length+gs.length := by
    induction gs generalizing vs with | nil=>simp | cons a gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
  exact (go _ []).trans (Nat.zero_add _)

private def Has (T : DAG n) (p : F4Poly n) := ∃i,i<T.gates.length ∧ dagPoly T i=p
private structure Ext (T U : DAG n) (s : ℕ) : Prop where
  len : U.gates.length=T.gates.length+s
  keep : ∀{p},Has T p→Has U p
private theorem Ext.thenDo {T U V : DAG n} {s t : ℕ} (a : Ext T U s) (b : Ext U V t) : Ext T V (s+t) :=
  ⟨by rw [b.len,a.len,Nat.add_assoc],fun h=>b.keep (a.keep h)⟩

private theorem emit (T : DAG n) (g : Gate n) (h : ok T.gates.length g) : ∃U,Ext T U 1 ∧ Has U (gateValue (dagValues T) g) := by
  let U:=push T g h
  have len : U.gates.length=T.gates.length+1 := by simp [U,push]
  have vals : dagValues U=dagValues T++[gateValue (dagValues T) g] := by simp [U,push,dagValues,List.foldl_append]
  refine ⟨U,⟨len,?_⟩,T.gates.length,by omega,?_⟩
  · rintro p ⟨i,hi,eq⟩; refine ⟨i,by omega,?_⟩; unfold dagPoly List.getD at *; rwa [vals,List.getElem?_append_left (by rwa [val_len])]
  · unfold dagPoly List.getD; rw [vals,←val_len T,List.getElem?_concat_length]; rfl
private theorem plus {T : DAG n} {p q : F4Poly n} (a : Has T p) (b : Has T q) : ∃U,Ext T U 1 ∧ Has U (padd p q) := by
  obtain ⟨i,hi,rfl⟩:=a; obtain ⟨j,hj,rfl⟩:=b; exact emit T (.add i j) ⟨hi,hj⟩
private theorem times {T : DAG n} {p q : F4Poly n} (a : Has T p) (b : Has T q) : ∃U,Ext T U 1 ∧ Has U (pmul p q) := by
  obtain ⟨i,hi,rfl⟩:=a; obtain ⟨j,hj,rfl⟩:=b; exact emit T (.mul i j) ⟨hi,hj⟩
private def embed (p : Poly n) : F4Poly n := ⟨p,0⟩
private abbrev BD := BooleanCorrectionIPSUniform.DAG
private theorem replay (P : BD (Fin n)) (T : DAG n) :
    ∃U,Ext T U P.gates.length ∧ ∀i<P.gates.length,Has U (embed (BooleanCorrectionIPSUniform.dagPoly P i)) := by
  have go (k : ℕ) (hk : k≤P.gates.length) : ∃U,Ext T U k ∧ ∀i<k,Has U (embed (BooleanCorrectionIPSUniform.dagPoly P i)) := by
    induction k with
    | zero=>exact ⟨T,⟨by simp,id⟩,by simp⟩
    | succ k ih=>
      have ik : k<P.gates.length := by omega
      obtain ⟨U,e,old⟩:=ih (by omega)
      have step : ∃V,Ext U V 1 ∧ Has V (embed (BooleanCorrectionIPSUniform.dagPoly P k)) := by
        have eq:=BooleanCorrectionIPSUniform.Wire.rule P (fun i=>X i : Fin n→Poly n) (⟨k,ik⟩ : Fin P.gates.length)
        change BooleanCorrectionIPSUniform.dagPoly P k=BooleanCorrectionIPSUniform.Wire.applyGate (fun i=>X i) (BooleanCorrectionIPSUniform.dagPoly P) P.gates[k] at eq
        have top:=P.referencesEarlier k ik; rw [List.getElem?_eq_getElem ik] at top; rw [eq]
        cases hg:P.gates[k] with
        | input i=>exact emit U (.input i) trivial
        | zero=>exact emit U .zero trivial
        | one=>exact emit U .one trivial
        | add a b=>rw [hg] at top; simpa [embed,padd,BooleanCorrectionIPSUniform.Wire.applyGate] using plus (old _ top.1) (old _ top.2)
        | mul a b=>rw [hg] at top; simpa [embed,pmul,BooleanCorrectionIPSUniform.Wire.applyGate] using times (old _ top.1) (old _ top.2)
      obtain ⟨V,f,y⟩:=step; refine ⟨V,e.thenDo f,?_⟩; intro i hi; by_cases eq : i=k; simpa [eq] using y; exact f.keep (old i (by omega))
  exact go _ le_rfl

private def weight : Gate n→ℕ | .input i=>i.val+1 | .zero | .one=>0 | .constant _=>2 | .add a b | .mul a b=>a+b+2

theorem f4_encoding_bound (c : DAG n) : dagEncodingBits c≤(n+2*c.gates.length+c.outputs.length+3)^2 := by
  let G:=c.gates.length; let O:=c.outputs.length
  have gw (g) (hg : g∈c.gates) : weight g≤n+2*G+2 := by
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hg; have top:=c.referencesEarlier i hi; rw [List.getElem?_eq_getElem hi,eq] at top
    cases g with
    | input v=>dsimp [weight]; have :=v.isLt; omega
    | zero | one | constant _=>simp [weight]
    | add a b | mul a b=>change a < i ∧ b < i at top; change a+b+2≤n+2*c.gates.length+2; omega
  have ow : ∀o∈c.outputs,o+1≤G := fun o ho=>c.outputsValid o ho
  have wg:=BooleanCorrectionIPSUniform.Construction.weight_bound _ _ _ gw; have wo:=BooleanCorrectionIPSUniform.Construction.weight_bound _ _ _ ow
  have eq : dagEncodingBits c=G+O+(c.gates.map weight).sum+(c.outputs.map (fun o=>o+1)).sum := by
    change G+O+c.gates.foldl (fun z g=>z+weight g) 0+c.outputs.foldl (fun z o=>z+o+1) 0=_
    simp only [Nat.add_assoc,BooleanCorrectionIPSUniform.Construction.fold_weight,Nat.zero_add]
  rw [eq]; change _≤(n+2*G+O+3)^2
  have a : G+O+(c.gates.map weight).sum+(c.outputs.map (fun o=>o+1)).sum≤G+O+G*(n+2*G+2)+O*G := by dsimp only [G,O] at *; omega
  apply a.trans
  calc _ ≤ G+O+G*(n+2*G+2)+O*(n+2*G+2) := Nat.add_le_add_left (Nat.mul_le_mul_left O (by omega)) _
       _ = (G+O)*(n+2*G+3) := by ring
       _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem combine_coefficients (A B : BooleanCorrectionIPSUniform.DAG (Fin n)) (la : A.outputs.length=n) (lb : B.outputs.length=n) :
    ∃Q : DAG n,Q.outputs.length=n ∧ Q.gates.length=A.gates.length+B.gates.length+1+2*n ∧
    ∀i:Fin n,(dagOutputs Q).getD i.val pzero=⟨(BooleanCorrectionIPSUniform.dagOutputsPoly A).getD i.val 0,(BooleanCorrectionIPSUniform.dagOutputsPoly B).getD i.val 0⟩ := by
  let T : DAG n:=⟨[],[],by simp,by simp⟩
  obtain ⟨S,hs,as⟩:=replay A T; obtain ⟨U,hu,bs⟩:=replay B S
  obtain ⟨V,hv,om⟩:=emit U (.constant ω) trivial
  change Has V ⟨C 0,C 1⟩ at om; simp only [map_zero,map_one] at om
  let z (i : Fin n) : F4Poly n:=⟨(BooleanCorrectionIPSUniform.dagOutputsPoly A).getD i.val 0,(BooleanCorrectionIPSUniform.dagOutputsPoly B).getD i.val 0⟩
  have ready (P : BD (Fin n)) (len : P.outputs.length=n) (Y : DAG n) (h : ∀j<P.gates.length,Has Y (embed (BooleanCorrectionIPSUniform.dagPoly P j))) (i : Fin n) : Has Y (embed ((BooleanCorrectionIPSUniform.dagOutputsPoly P).getD i.val 0)) := by
    have hi : i.val<P.outputs.length := by rw [len]; exact i.isLt
    have mem:=List.getElem_mem (l:=P.outputs) hi
    change Has Y (embed ((P.outputs.map (BooleanCorrectionIPSUniform.dagPoly P)).getD i.val 0)); simpa [List.getD,List.getElem?_map,List.getElem?_eq_getElem hi] using h _ (P.outputsValid _ mem)
  have go (k : ℕ) (hk : k≤n) : ∃W,Ext V W (2*k) ∧ ∀j:Fin n,j.val<k→Has W (z j) := by
    induction k with
    | zero=>exact ⟨V,⟨by simp,id⟩,by simp⟩
    | succ k ih=>
      have kk : k<n := by omega
      let i:Fin n:=⟨k,kk⟩; obtain ⟨Y,a,old⟩:=ih (by omega)
      obtain ⟨W,b,pb⟩:=times (a.keep om) (a.keep (hv.keep (ready B lb U bs i)))
      obtain ⟨Z,c,sz⟩:=plus (b.keep (a.keep (hv.keep (hu.keep (ready A la S as i))))) pb
      have here : Has Z (z i) := by simpa [z,padd,pmul,embed] using sz
      refine ⟨Z,by simpa [Nat.mul_succ,Nat.add_assoc] using (a.thenDo b).thenDo c,?_⟩
      intro j hj; by_cases eq:j.val=k; exact (show j=i from Fin.ext eq) ▸ here; exact c.keep (b.keep (old j (by omega)))
  obtain ⟨W,hw,all⟩:=go n le_rfl
  let ix (j : Fin n):=Classical.choose (all j j.isLt); have spec (j : Fin n) : ix j<W.gates.length ∧ dagPoly W (ix j)=z j := Classical.choose_spec (all j j.isLt)
  let Q : DAG n:={W with outputs:=List.ofFn ix,outputsValid:=by intro k hk; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hk; exact (spec i).1}
  refine ⟨Q,by simp [Q],?_,?_⟩
  · change W.gates.length= _; have a:=hs.len; have b:=hu.len; have c:=hv.len; have d:=hw.len; change S.gates.length=0+_ at a; omega
  · intro i; change ((List.ofFn ix).map (dagPoly W)).getD i.val pzero=z i; rw [List.map_ofFn]; simpa [List.getD,List.getElem?_ofFn,i.isLt] using (spec i).2

end ExtensionLinearFactorIPSCore.Four

-- GeneralToExtension
noncomputable section
open MvPolynomial
namespace ExtensionLinearFactorIPSCore.Four
open BooleanCorrectionIPSUniform.Construction
local instance bn (n : ℕ) : OfNat Bound n := ⟨Bound.num n⟩
local instance : Add Bound := ⟨Bound.plus⟩
local instance : Mul Bound := ⟨Bound.times⟩
local instance : Pow Bound ℕ := ⟨Bound.power⟩

theorem general_to_extension : FixedF2P06→UniformF4LinearCorrection := by
  intro h; obtain ⟨k,c,correct⟩:=GeneralCoreTransfer.correction_iff.mp h
  let x:=Bound.X; let g:Bound:=2+12*x; let enc:Bound:=(x+2*g+2+3)^(2:ℕ)
  let e:Bound:=(x+enc+x+1)^k*Bound.num c; let G:Bound:=e+e+1+2*x
  let size:Bound:=(x+2*G+x+3)^(2:ℕ); let lim:Bound:=size+e
  refine ⟨lim.k,lim.c,?_⟩; intro n E _ hz
  let P:=product E; let B:=n+edgeEncodingBits E+P.one.totalDegree+P.omega.totalDegree+1
  have pos : 1≤B := by dsimp [B]; omega
  have hn : n≤B := by dsimp [B]; omega
  have hm : E.length≤B := by dsimp [B,edgeEncodingBits]; omega
  have d1 : P.one.totalDegree≤B := by dsimp [B]; omega
  have dw : P.omega.totalDegree≤B := by dsimp [B]; omega
  obtain ⟨T,i,im,j,jm,iv,jv,glen,olen⟩:=product_coordinates n E
  have gg : T.gates.length≤g.f B := by rw [glen]; change _≤2+12*B; omega
  have ee : BooleanCorrectionIPSUniform.dagEncodingBits T Fin.val≤enc.f B := by
    apply (encoding_bound T Fin.val n (fun i=>i.isLt.le)).trans; rw [olen]; change _≤(B+2*g.f B+2+3)^2; gcongr
  have inp (r : ℕ) (dr : (BooleanCorrectionIPSUniform.dagPoly T r).totalDegree≤B) :
      (n+BooleanCorrectionIPSUniform.dagEncodingBits T Fin.val+(BooleanCorrectionIPSUniform.dagPoly T r).totalDegree+1)^k*c≤e.f B := by
    apply Nat.mul_le_mul_right; apply Nat.pow_le_pow_left; change _≤B+enc.f B+B+1; omega
  have z1 : BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly T i) := by
    intro a; rw [iv]; exact congrArg F4.one (hz a)
  have zw : BooleanCorrectionIPSUniform.BooleanZero (BooleanCorrectionIPSUniform.dagPoly T j) := by
    intro a; rw [jv]; exact congrArg F4.omega (hz a)
  obtain ⟨A,la,ida,da,sa⟩:=correct n T i im z1; obtain ⟨C,lc,idc,dc,sc⟩:=correct n T j jm zw
  have ai:=inp i (iv ▸ d1); have cj:=inp j (jv ▸ dw)
  have ga := (gates_le_bits A Fin.val).trans (sa.trans ai); have gc := (gates_le_bits C Fin.val).trans (sc.trans cj)
  obtain ⟨Q,ql,qg,out⟩:=combine_coefficients A C la lc
  have gq : Q.gates.length≤G.f B := by rw [qg]; change _≤e.f B+e.f B+1+2*B; omega
  have qe : dagEncodingBits Q≤size.f B := by apply (f4_encoding_bound Q).trans; rw [ql]; change _≤(B+2*G.f B+B+3)^2; gcongr
  refine ⟨Q,⟨by simpa [dagOutputs] using ql,?_,?_⟩,?_,?_⟩
  · simp_rw [out]; change BooleanCorrectionIPSUniform.dagPoly T i=_ at ida; rwa [iv] at ida
  · simp_rw [out]; change BooleanCorrectionIPSUniform.dagPoly T j=_ at idc; rwa [jv] at idc
  · intro t; rw [out]; exact (max_le ((da t).trans ai) ((dc t).trans cj)).trans ((Nat.le_add_left _ _).trans (lim.ok B pos))
  · exact qe.trans ((Nat.le_add_right _ _).trans (lim.ok B pos))

end ExtensionLinearFactorIPSCore.Four

-- FieldEquivalence
noncomputable section
namespace ExtensionLinearFactorIPSCore.Four.Down
open BooleanCorrectionIPSUniform.Construction
local instance bn (n : ℕ) : OfNat Bound n := ⟨Bound.num n⟩
local instance : Add Bound := ⟨Bound.plus⟩
local instance : Mul Bound := ⟨Bound.times⟩
local instance : Pow Bound ℕ := ⟨Bound.power⟩

set_option maxHeartbeats 800000 in
theorem field_to_regular : UniformF4LinearCorrection→RegularPositiveNAECore.UniformRegularNAECorrection := by
  rintro ⟨k,c,h⟩
  let x:=Bound.X; let charged:Bound:=x+x+x*(3*x+3); let e:Bound:=(x+charged+x+x+1)^k*Bound.num c
  let count:Bound:=2+12*x+2+7*e+x*(53+x*3)+1+4*x
  let bits:Bound:=(x+2*count+x+3)^(2:ℕ); let degrees:Bound:=e+2*x; let cap:Bound:=bits+degrees
  refine ⟨cap.k,cap.c,?_⟩; intro n m H hz
  let B:=RegularPositiveNAECore.instanceEncodingBits n m+(RegularPositiveNAECore.regularNAEProduct H).totalDegree+1
  have hn : n≤B := by dsimp [B,RegularPositiveNAECore.instanceEncodingBits]; omega
  have hm : m≤B := by dsimp [B,RegularPositiveNAECore.instanceEncodingBits]; omega
  have pos : 1≤B := by dsimp [B]; omega
  let l:=edgeList H; have len : l.length=m := List.length_ofFn
  have input : edgeEncodingBits l≤charged.f B := by apply (bits_of_edges H).trans; change _≤B+B+B*(3*B+3); gcongr
  have prod:=product_deg l; have d1 : (product l).one.totalDegree≤B:=(le_max_left ..).trans (prod.trans (len ▸ hm)); have d2 : (product l).omega.totalDegree≤B:=(le_max_right ..).trans (prod.trans (len ▸ hm))
  let E:=(n+edgeEncodingBits l+(product l).one.totalDegree+(product l).omega.totalDegree+1)^k*c
  have he : E≤e.f B := by apply Nat.mul_le_mul_right; apply Nat.pow_le_pow_left; change _≤B+charged.f B+B+B+1; omega
  obtain ⟨Q,id,dq,cq⟩:=h n l (admissible H) (field_zero H hz)
  obtain ⟨S,sl,eq,ds,sg⟩:=scalar_dag l Q E id cq dq
  have cs : S.gates.length≤count.f B := by apply sg.trans; unfold gates; rw [len]; change _≤2+12*B+2+7*e.f B+B*(53+B*3)+1+4*B; gcongr
  have bs : BooleanCorrectionIPSUniform.dagEncodingBits S Fin.val≤bits.f B := by apply (encoding_bound S Fin.val n (fun j=>j.isLt.le)).trans; rw [sl]; change _≤(B+2*count.f B+B+3)^2; gcongr
  have vs : E+2*l.length≤degrees.f B := Nat.add_le_add he (Nat.mul_le_mul_left 2 (len ▸ hm))
  let U:=RegularPositiveNAECore.GeneralCoreTransfer.fromBase S
  refine ⟨U,sl,?_,?_,?_⟩
  · change RegularPositiveNAECore.regularNAEProduct H=∑i:Fin n,RegularPositiveNAECore.boolAxiom i*(RegularPositiveNAECore.dagOutputsPoly (RegularPositiveNAECore.GeneralCoreTransfer.fromBase S)).getD i.val 0
    rw [RegularPositiveNAECore.GeneralCoreTransfer.from_outs,←scalar_product]; exact eq
  · intro i; change ((RegularPositiveNAECore.dagOutputsPoly (RegularPositiveNAECore.GeneralCoreTransfer.fromBase S)).getD i.val 0).totalDegree≤_; rw [RegularPositiveNAECore.GeneralCoreTransfer.from_outs]
    exact (ds i).trans (vs.trans ((Nat.le_add_left ..).trans (cap.ok B pos)))
  · change RegularPositiveNAECore.dagEncodingBits (RegularPositiveNAECore.GeneralCoreTransfer.fromBase S) Fin.val≤_; rw [RegularPositiveNAECore.GeneralCoreTransfer.from_cost]
    exact bs.trans ((Nat.le_add_right ..).trans (cap.ok B pos))

theorem extension_to_general : UniformF4LinearCorrection→FixedF2P06 := fun h=>GeneralCoreTransfer.correction_iff.mpr (RegularPositiveNAECore.GeneralCoreTransfer.correction_iff.mp (RegularPositiveNAECore.Gadget.Circuit.nae_to_general (field_to_regular h)))
end ExtensionLinearFactorIPSCore.Four.Down

theorem ExtensionLinearFactorIPSCore.extension_linear_factor_iff_f2_p06 : ExtensionLinearFactorIPSCore.ExtensionLinearFactorIPSCore :=
  ⟨ExtensionLinearFactorIPSCore.GeneralCoreTransfer.shared_equivalence,ExtensionLinearFactorIPSCore.Four.general_to_extension,ExtensionLinearFactorIPSCore.Four.Down.extension_to_general⟩

theorem solution : ExtensionLinearFactorIPSCore.ExtensionLinearFactorIPSCore := ExtensionLinearFactorIPSCore.extension_linear_factor_iff_f2_p06

#print axioms solution
