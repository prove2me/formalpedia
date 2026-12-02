-- Prove2me | solution 1 for HypercubeCanonicalCoefficientsROABPObstruction.candidateTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T14:02:22.721551+00:00
-- url     : https://prove2.me/submissions/e8ac1c5c-d1e9-4228-be16-cf50716d4641

import Definitions.hex_65.hex_73.Def_Def_HypercubeCanonicalCoefficientsROABPObstruction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Source module: HypercubeLocalParity
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction

theorem bad_parity_indicator_sum {I σ : Type*} [Fintype I] (c : F2) (x : I → MvPolynomial σ F2) :
    (∑ p : I→Bool, if (∑ i,if p i then (1:F2) else 0) ≠ c then ∏ i,if p i then x i else 1+x i else 0) = C c + ∑ i,x i := by
  let g (i : I) (b : Bool) := if b then x i else 1+x i
  let wt (p : I→Bool) := ∏ i,g i (p i)
  let bit (b : Bool) : F2 := if b then 1 else 0
  let par (p : I→Bool) := ∑ i, bit (p i)
  have norm (i : I) : (∑ b,g i b)=1 := by
    simp only [Fintype.sum_bool,g,if_true,Bool.false_eq_true,if_false]; rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have mass : (∑ p,wt p)=1 := by change (∑ p : I→Bool,∏ i,g i (p i))=1; rw [←Fintype.prod_sum]; exact Finset.prod_eq_one (fun i _=>norm i)
  have marg (j : I) : (∑ p : I→Bool,(C (bit (p j)))*wt p)=x j := by
    let u (i : I) (b : Bool) := if i=j then (C (bit b))*g i b else g i b
    have row (p : I→Bool) : C (bit (p j))*wt p=∏ i,u i (p i) := by
      by_cases hb : p j=true
      · simp only [hb,bit,if_true,map_one,one_mul]; unfold wt; apply Finset.prod_congr rfl; intro i _
        by_cases hi : i=j; subst i; simp [hb,u,bit]; simp [u,hi]
      · have hz : u j (p j)=0 := by simp [hb,u,bit]
        rw [Finset.prod_eq_zero (f:=fun i=>u i (p i)) (Finset.mem_univ _) hz]; simp [bit,hb]
    simp_rw [row]; rw [←Fintype.prod_sum,Finset.prod_eq_single j]
    · simp [Fintype.sum_bool,u,bit,g]
    · intro i _ ne; simpa [u,ne] using norm i
    · simp
  have scalar (s : F2) : (if s≠c then (1:F2) else 0) = c+s := by fin_cases c <;> fin_cases s <;> decide
  have weight (p : I→Bool) : (if par p ≠ c then wt p else 0) = (C c + ∑ i,C (bit (p i)))*wt p := by
    rw [←map_sum,←map_add,←scalar]; by_cases h : par p ≠ c <;> simp [par] at h ⊢ <;> simp [h]
  change (∑ p,if par p ≠ c then wt p else 0) = _
  simp_rw [weight,add_mul,Finset.sum_mul]; rw [Finset.sum_add_distrib,←Finset.mul_sum,mass,mul_one, Finset.sum_comm]
  simp only [marg]

end HypercubeCanonicalCoefficientsROABPObstruction

-- Source module: CubeCutIsoperimetry
noncomputable section
open scoped BigOperators
open Classical
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def cnt (p : Bool) : ℕ := if p then 1 else 0
def mass {t : ℕ} (S : Vertex t→Bool) := ∑ v,cnt (S v)
def boundary {t : ℕ} (S : Vertex t→Bool) := ∑ v : Vertex t,∑ i : Fin t,if v i=false ∧ S v≠S (Function.update v i true) then 1 else (0:ℕ)
def slice {t : ℕ} (S : Vertex (t+1)→Bool) (b : Bool) : Vertex t→Bool := fun v=>S (Fin.cons b v)
def delta {t : ℕ} (A B : Vertex t→Bool) := ∑v,cnt (A v != B v)

theorem sum_slices {t : ℕ} (f : Vertex (t+1)→ℕ) : (∑v,f v)=(∑v : Vertex t,f (Fin.cons false v))+(∑v : Vertex t,f (Fin.cons true v)) := by
  rw [←(Fin.consEquiv (fun _:Fin (t+1)=>Bool)).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]; exact Nat.add_comm _ _

theorem mass_succ {t : ℕ} (S : Vertex (t+1)→Bool) : mass S=mass (slice S false)+mass (slice S true) := sum_slices _

theorem update_zero {t : ℕ} (x y : Bool) (u : Vertex t) : Function.update (Fin.cons (α:=fun _ : Fin (t+1)=>Bool) x u) 0 y=Fin.cons (α:=fun _ : Fin (t+1)=>Bool) y u := by
  funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp

theorem boundary_succ {t : ℕ} (S : Vertex (t+1)→Bool) : boundary S=boundary (slice S false)+boundary (slice S true)+delta (slice S false) (slice S true) := by
  unfold boundary; rw [sum_slices]; simp_rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,update_zero,←Fin.cons_update,true_and,Bool.true_eq_false,false_and,if_false,zero_add,Finset.sum_add_distrib]
  unfold delta slice cnt; simp only [bne_iff_ne,ne_eq]; omega

theorem mass_bound {t : ℕ} (A : Vertex t→Bool) : mass A≤2^t := by
  calc mass A ≤ ∑ _ : Vertex t,1 := Finset.sum_le_sum (fun _ _=>by unfold cnt; split <;> omega)
       _ = _ := by simp [Fintype.card_fun]

theorem delta_bound {t : ℕ} (A B : Vertex t→Bool) : mass A≤mass B+delta A B ∧ mass B≤mass A+delta A B := by
  have step : ∀ x y : Bool,cnt x ≤ cnt y+cnt (x != y) ∧ cnt y ≤ cnt x+cnt (x != y) := by decide
  unfold mass delta; rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]; constructor
  · exact Finset.sum_le_sum (fun v _=>(step _ _).1)
  · exact Finset.sum_le_sum (fun v _=>(step _ _).2)

def Profile (n s d : ℕ) : Prop := 2*s≤d ∨ n≤2*d ∨ 2*(n-s)≤d

theorem glue_profile {n a b A B D : ℕ} (ha : a≤n) (hb : b≤n) (hx : Profile n a A) (hy : Profile n b B) (hab : a≤b+D) (hba : b≤a+D) : Profile (n*2) (a+b) (A+B+D) := by unfold Profile at *; omega

theorem cube_expansion {t : ℕ} (S : Vertex t→Bool) : Profile (2^t) (mass S) (boundary S) := by
  induction t with
  | zero =>
    have sub : Subsingleton (Vertex 0) := inferInstance
    let z : Vertex 0 := Fin.elim0
    have allv (v : Vertex 0) : S v=S z := congrArg S (Subsingleton.elim _ _)
    unfold mass boundary Profile; simp only [allv,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_zero,one_smul,Finset.univ_eq_empty,Finset.sum_empty]; cases hz : S z <;> decide
  | succ t ih =>
    rw [Nat.pow_succ,mass_succ,boundary_succ]; exact glue_profile (mass_bound _) (mass_bound _) (ih _) (ih _) (delta_bound _ _).1 (delta_bound _ _).2

theorem balanced_boundary {t : ℕ} (S : Vertex t→Bool) (lo : 2^t≤4*mass S) (hi : 4*mass S≤3*2^t) : 2^t≤2*boundary S := by
  have h:=cube_expansion S; unfold Profile at h; omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: HypercubeLinearSource
noncomputable section
open scoped BigOperators
open Classical MvPolynomial
namespace HypercubeCanonicalCoefficientsROABPObstruction

theorem subtype_as_if {ι R : Type*} [Fintype ι] [AddCommMonoid R] (p : ι→Prop) [DecidablePred p] (f : ι→R) :
    (∑ a : Subtype p, f a.val) = ∑ a : ι,if p a then f a else 0 := by
  rw [←Finset.sum_filter]; exact (Finset.sum_subtype _ (fun _=>by simp) f).symm

theorem incidences_cancel {t : ℕ} : (∑ v : Vertex t,∑ i : IncidentEdge v, X i.val)=0 := by
  have step (v : Vertex t) := subtype_as_if (fun e : Edge t=>Incident e v) (X (t:=t))
  simp_rw [step]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro e _
  have different : e.val.1 ≠ otherEnd e := by
    intro h; have eq := congrFun h e.val.2; simpa [otherEnd,e.property] using eq
  have sides : Finset.univ.filter (Incident e) = {e.val.1,otherEnd e} := by ext v; simp [Incident,eq_comm]
  rw [←Finset.sum_filter,sides,Finset.sum_insert (by simpa using different),Finset.sum_singleton,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 1500000 in
theorem source_correct {t : ℕ} (c : Vertex t→F2) (charge : OddCharge t c) : LinearSourceCorrect c := by
  classical
  have parts : (∑ cl : Clause c,clauseViolation cl.val) = 1 := by
    rw [subtype_as_if (BadMode c),Fintype.sum_sigma]
    have he (v : Vertex t) : (∑ p : Pattern v,if BadMode c ⟨v,p⟩ then clauseViolation ⟨v,p⟩ else 0) = C (c v)+∑ e : IncidentEdge v,X e.val := by
      apply Eq.trans _ (bad_parity_indicator_sum (I:=IncidentEdge v) (σ:=Edge t) (c v) (fun e=>X e.val))
      apply Finset.sum_congr
      · congr 1; exact Subsingleton.elim _ _
      · intro p _; unfold BadMode clauseViolation
        by_cases hp : (∑ i : IncidentEdge v,if p i then (1:F2) else 0) ≠ c v <;> simp only [hp,if_pos,if_false,not_false_eq_true]
    simp_rw [he]; rw [Finset.sum_add_distrib,incidences_cancel,add_zero,←map_sum]; change C (∑v,c v)=1; rw [charge,map_one]
  refine ⟨(totalDegree_finsetSum _ _).trans ?_,?_,?_⟩
  · apply Finset.sup_le; intro cl _; simp
  · simp [linearSourceIPS,zeroSubstitution]
  · simpa [linearSourceIPS,constraintSubstitution] using parts

end HypercubeCanonicalCoefficientsROABPObstruction

-- Source module: CubeIncidenceCounting
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def edgeAt {t : ℕ} (v : Vertex t) (i : Fin t) : Edge t := ⟨(Function.update v i false,i),by simp⟩

theorem edgeAt_incident {t : ℕ} (v : Vertex t) (i : Fin t) : Incident (edgeAt v i) v := by
  cases h : v i
  · left; change Function.update v i false=v; rw [←h,Function.update_eq_self]
  · right; change Function.update (Function.update v i false) i true=v; rw [Function.update_idem,←h,Function.update_eq_self]

theorem edgeAt_unique {t : ℕ} {v : Vertex t} {e : Edge t} (h : Incident e v) : edgeAt v e.val.2=e := by
  have base : Function.update e.val.1 e.val.2 false=e.val.1 :=
    (congrArg (Function.update e.val.1 e.val.2) e.property.symm).trans (Function.update_eq_self _ _)
  rcases h with h|h <;> subst v
  · exact Subtype.ext (Prod.ext base rfl)
  · apply Subtype.ext; apply Prod.ext
    · change Function.update (Function.update e.val.1 e.val.2 true) e.val.2 false=e.val.1; rw [Function.update_idem]; exact base
    · rfl

def incidentEquiv {t : ℕ} (v : Vertex t) : Fin t ≃ IncidentEdge v where
  toFun i := ⟨edgeAt v i,edgeAt_incident v i⟩
  invFun e := e.val.val.2
  left_inv _ := rfl
  right_inv e := Subtype.ext (edgeAt_unique e.property)

theorem two_ends {t : ℕ} (e : Edge t) : e.val.1≠otherEnd e := by intro h; have b:=congrFun h e.val.2; simpa [otherEnd,e.property] using b

theorem sum_at_edges {t : ℕ} (w : Vertex t→Edge t→ℕ) : (∑ v : Vertex t,∑ i : Fin t,w v (edgeAt v i))=∑e : Edge t,(w e.val.1 e+w (otherEnd e) e) := by
  have stage (v : Vertex t) : (∑i,w v (edgeAt v i))=∑e : Edge t,if Incident e v then w v e else 0 := by
    rw [←subtype_as_if (fun e : Edge t=>Incident e v) (w v)]; exact (incidentEquiv v).sum_comp (fun e=>w v e.val)
  simp_rw [stage]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
  have ss : Finset.univ.filter (Incident e)={e.val.1,otherEnd e} := by ext v; simp [Incident,eq_comm]
  rw [←Finset.sum_filter,ss,Finset.sum_insert (by simpa using two_ends e),Finset.sum_singleton]

theorem regular_sum {t : ℕ} (f : Vertex t→ℕ) : (∑e : Edge t,(f e.val.1+f (otherEnd e)))=t*∑v,f v := by
  rw [←sum_at_edges (fun v _=>f v)]; simp [Finset.mul_sum]

theorem edge_mass {t : ℕ} (f : Edge t→ℕ) : (∑v : Vertex t,∑i : Fin t,f (edgeAt v i))=2*∑e,f e := by
  rw [sum_at_edges (fun _ e=>f e),Finset.sum_add_distrib]; omega

theorem boundary_edges {t : ℕ} (S : Vertex t→Bool) : boundary S=∑e : Edge t,cnt (S e.val.1 != S (otherEnd e)) := by
  let W (v : Vertex t) (e : Edge t) := if v=e.val.1 then cnt (S e.val.1 != S (otherEnd e)) else 0
  have dir (v : Vertex t) (i : Fin t) : (if v i=false ∧ S v≠S (Function.update v i true) then 1 else 0)=W v (edgeAt v i) := by
    cases h : v i
    · have L : Function.update v i false=v := by rw [←h,Function.update_eq_self]
      simp [W,edgeAt,otherEnd,L,h,cnt]
    · have L : v ≠ Function.update v i false := by intro eq; have cc:=congrFun eq i; simp [h] at cc
      simp [W,edgeAt,h,L]
  unfold boundary; simp_rw [dir]; rw [sum_at_edges]; apply Finset.sum_congr rfl; intro e _; simp [W,(two_ends e).symm]

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeMixedBoundary
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def exterior (x y : Bool) := !x && !y

theorem separator_mass {t : ℕ} (ht : 4≤t) (A B : Vertex t→Bool)
    (hd : ∀v,A v=true → B v=false) (ha : 2*mass A≤2^t) (hb : 2*mass B≤2^t)
    (cross₁ : ∀e : Edge t,A e.val.1=true → B (otherEnd e)=false)
    (cross₂ : ∀e : Edge t,A (otherEnd e)=true → B e.val.1=false) :
    2^t≤t*mass (fun v=>exterior (A v) (B v)) := by
  let M (v : Vertex t) := exterior (A v) (B v)
  have unit : ∀x y : Bool,(x=true → y=false) → cnt x+cnt y+cnt (exterior x y)=1 := by decide
  have allmass : mass A+mass B+mass M=2^t := by
    unfold mass; rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]; calc
      _ = ∑ _ : Vertex t,1 := Finset.sum_congr rfl (fun v _=>unit _ _ (hd v))
      _ = _ := by simp [Fintype.card_fun]
  have localBound : ∀x y z w : Bool,(x=true → y=false) → (z=true → w=false) → (x=true → w=false) → (z=true → y=false) →
      cnt (x != z)+cnt (y != w) ≤ cnt (exterior x y)+cnt (exterior z w) := by decide
  have envelope : boundary A+boundary B≤t*mass M := by
    rw [boundary_edges,boundary_edges,←Finset.sum_add_distrib]; change _ ≤t*∑v,cnt (M v)
    rw [←regular_sum]; exact Finset.sum_le_sum (fun e _=>localBound _ _ _ _ (hd _) (hd _) (cross₁ e) (cross₂ e))
  change 2^t≤t*mass M
  by_cases large : 2^t≤4*mass M
  · exact large.trans (Nat.mul_le_mul_right _ ht)
  · have ba := balanced_boundary A (by omega) (by omega)
    have bb := balanced_boundary B (by omega) (by omega)
    omega

def mono {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) := decide (∀i : Fin t,col (edgeAt v i)=b)

theorem mixed_cut {t : ℕ} (ht : 4≤t) (col : Edge t→Bool) (half : (∑e,cnt (col e))=(∑e,cnt (!(col e)) )) :
    2^t≤t*mass (fun v=>exterior (mono col true v) (mono col false v)) := by
  have hex (v : Vertex t) (e : Edge t) (h : Incident e v) (c : Bool) (mc : mono col c v=true) : col e=c := by
    have k := (of_decide_eq_true mc) e.val.2; rwa [edgeAt_unique h] at k
  have countBoth (b : Bool) : 2*(∑e : Edge t,cnt (col e == b))=∑e : Edge t,1 := by
    have sum : (∑ e : Edge t,(cnt (col e)+cnt (!(col e))))=∑ _ : Edge t,1 := Finset.sum_congr rfl (fun e _=>by cases col e <;> decide)
    have no (x : Bool) : (x==false)= !x := by cases x <;> rfl
    have yes (x : Bool) : (x==true)=x := by cases x <;> rfl
    rw [Finset.sum_add_distrib] at sum; cases b <;> simp only [no,yes] <;> omega
  have degtotal := regular_sum (t:=t) (fun _=>1)
  have redges : 2*(∑ _ : Edge t,1)=t*2^t := by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,smul_eq_mul,Nat.mul_one,Nat.mul_comm 2] using degtotal
  have bound (b : Bool) : 2*mass (mono col b)≤2^t := by
    have p (v : Vertex t) : t*cnt (mono col b v)≤∑i : Fin t,cnt (col (edgeAt v i) == b) := by
      cases eq : mono col b v
      · simp [cnt]
      · have all := of_decide_eq_true eq
        simp [all,cnt]
    have k := Finset.sum_le_sum (s:=Finset.univ) (fun v _=>p v)
    rw [←Finset.mul_sum,edge_mass (fun e=>cnt (col e == b)),countBoth] at k
    change t*mass (mono col b)≤_ at k
    apply Nat.le_of_mul_le_mul_left (c:=t); calc
      t*(2*mass (mono col b))=2*(t*mass (mono col b)) := by ac_rfl
      _ ≤2*(∑ _ : Edge t,1) := Nat.mul_le_mul_left _ k
      _ = _ := redges
    omega
  refine separator_mass ht _ _ ?_ (bound _) (bound _) ?_ ?_
  · intro v red; apply Bool.eq_false_of_not_eq_true; intro blue
    let i : Fin t := ⟨0,by omega⟩; have p := hex v (edgeAt v i) (edgeAt_incident v i) true red; have q := hex v (edgeAt v i) (edgeAt_incident v i) false blue; simp [p] at q
  · intro e red; apply Bool.eq_false_of_not_eq_true; intro blue; have p := hex _ e (.inl rfl) true red; have q:=hex _ e (.inr rfl) false blue; simp [p] at q
  · intro e red; apply Bool.eq_false_of_not_eq_true; intro blue; have p:=hex _ e (.inr rfl) true red; have q:=hex _ e (.inl rfl) false blue; simp [p] at q

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeEdgeDerivative
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction

def bitScalar (x : Bool) : F2 := if x then 1 else 0
def evAt {t : ℕ} (a : Edge t→Bool) := eval (fun i=>bitScalar (a i))
def patternAt {t : ℕ} (a : Edge t→Bool) (v : Vertex t) : Pattern v := fun i=>a i.val

theorem bool_gen_val {t : ℕ} (a : Edge t→Bool) (e : Edge t) : evAt a (booleanGenerator e)=0 := by
  cases ha : a e <;> simp [evAt,booleanGenerator,X,bitScalar,ha,CharTwo.add_self_eq_zero]

theorem bool_gen_slope {t : ℕ} (e f : Edge t) : pderiv e (booleanGenerator f)=(if f=e then (1:Poly t) else 0) := by
  by_cases eq : f=e
  · subst f; simp only [booleanGenerator,sq,map_add,pderiv_mul,X,pderiv_X_self,one_mul,mul_one,CharTwo.add_self_eq_zero,zero_add,eq_self,ite_true]
  · simp [booleanGenerator,sq,pderiv_mul,X,pderiv_X_of_ne eq,eq]

theorem coefficient_derivative {t : ℕ} {c : Vertex t→F2} (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (a : Edge t→Bool) (e : Edge t) : evAt a (Q e)=evAt a (pderiv e (canonicalProduct c)) := by
  rw [show canonicalProduct c=∑ f,booleanGenerator f*Q f from cert,map_sum,map_sum]; symm; rw [Finset.sum_eq_single e]
  · rw [pderiv_mul,map_add,map_mul,map_mul,bool_gen_val,zero_mul,add_zero,bool_gen_slope,if_pos rfl,map_one,one_mul]
  · intro f _ ne; rw [pderiv_mul,map_add,map_mul,map_mul,bool_gen_val,bool_gen_slope,if_neg ne,map_zero]; simp
  · simp

def lit {t : ℕ} (e : Edge t) (b : Bool) : Poly t := if b then X e else 1+X e

theorem lit_val {t : ℕ} (a : Edge t→Bool) (e : Edge t) (b : Bool) : evAt a (lit e b)=(if b=a e then 1 else 0) := by
  cases ha : a e <;> cases b <;> simp [lit,evAt,X,bitScalar,ha,CharTwo.add_self_eq_zero]

theorem lit_slope {t : ℕ} (e f : Edge t) (b : Bool) : pderiv e (lit f b)=(if f=e then 1 else 0) := by
  cases b <;> by_cases eq : f=e <;> simp [lit,X,eq,pderiv_X_of_ne,pderiv_one]

theorem clause_value {t : ℕ} (a : Edge t→Bool) (p : LocalMode t) : evAt a (clauseViolation p)=(if p.2=patternAt a p.1 then 1 else 0) := by
  change evAt a (∏ i : IncidentEdge p.1,lit i.val (p.2 i))=_; rw [map_prod]; simp_rw [lit_val]; by_cases h : p.2=patternAt a p.1
  · simp [h,patternAt]
  · obtain ⟨j,hj⟩ : ∃j,p.2 j≠ a j.val := by by_contra! hall; exact h (funext hall)
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]

theorem clause_matched_slope {t : ℕ} (a : Edge t→Bool) (p : LocalMode t) (hm : p.2=patternAt a p.1) (e : Edge t) : evAt a (pderiv e (clauseViolation p))=(if Incident e p.1 then 1 else 0) := by
  change evAt a (pderiv e (∏i : IncidentEdge p.1,lit i.val (p.2 i)))=_
  have hval (s : Finset (IncidentEdge p.1)) : evAt a (∏i∈s,lit i.val (p.2 i))=1 := by
    rw [map_prod]; apply Finset.prod_eq_one; intro i _; rw [lit_val,hm]; exact if_pos rfl
  have hs (s : Finset (IncidentEdge p.1)) : evAt a (pderiv e (∏i∈s,lit i.val (p.2 i)))=∑i∈s,if i.val=e then 1 else 0 := by
    induction s using Finset.induction_on with
    | empty => simp [pderiv_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,pderiv_mul,map_add,map_mul,map_mul,ih,hval,lit_slope,lit_val,hm,if_pos (show patternAt a p.1 i=a i.val from rfl),one_mul,mul_one]
      by_cases h : i.val=e <;> simp [h]
  rw [hs]; by_cases hin : Incident e p.1
  · let j : IncidentEdge p.1 := ⟨e,hin⟩
    rw [if_pos hin,Finset.sum_eq_single j]
    · exact if_pos rfl
    · intro i _ ne; exact if_neg (fun h=>ne (Subtype.ext h))
    · simp
  · rw [if_neg hin]; apply Finset.sum_eq_zero; intro i _
    have ne : i.val ≠ e := fun h => hin (h ▸ i.property)
    exact if_neg ne

end HypercubeCanonicalCoefficientsROABPObstruction

-- Source module: CubeEdgeEvents
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction

def BadAt {t : ℕ} (c : Vertex t→F2) (a : Edge t→Bool) (v : Vertex t) := BadMode c ⟨v,patternAt a v⟩

theorem exists_bad_at {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (a : Edge t→Bool) : ∃ v,BadAt c a v := by
  by_contra! hn
  have hc := (source_correct c odd).2.2
  have hpol : (∑cl : Clause c,clauseViolation cl.val)=1 := by simpa [linearSourceIPS,constraintSubstitution] using hc
  have e := congrArg (evAt a) hpol
  rw [map_sum,map_one] at e
  have z (cl : Clause c) : evAt a (clauseViolation cl.val)=0 := by
    rw [clause_value,if_neg]; intro eq; exact hn cl.val.1 (by rcases cl with ⟨⟨v,p⟩,hp⟩; change p=patternAt a v at eq; subst p; exact hp)
  simp_rw [z,Finset.sum_const_zero] at e; exact zero_ne_one e

theorem coefficient_at_bad {t : ℕ} {c : Vertex t→F2} (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (a : Edge t→Bool) (e : Edge t) (v : Vertex t) (bad : BadAt c a v) :
    evAt a (Q e) = if Incident e v ∧ (∀w,BadAt c a w → w=v) then 1 else 0 := by
  let k : Clause c := ⟨⟨v,patternAt a v⟩,bad⟩
  let F (cl : Clause c) := 1+clauseViolation cl.val
  let S : Finset (Clause c) := Finset.univ.erase k
  have split : canonicalProduct c=F k*∏cl∈S,F cl := (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k)).symm
  have fk : evAt a (F k)=0 := by change evAt a (1+clauseViolation ⟨v,patternAt a v⟩)=_; rw [map_add,map_one,clause_value,if_pos rfl,CharTwo.add_self_eq_zero]
  have df : evAt a (pderiv e (F k))=(if Incident e v then 1 else 0) := by change evAt a (pderiv e (1+clauseViolation ⟨v,patternAt a v⟩))=_; rw [map_add,pderiv_one,zero_add]; exact clause_matched_slope a _ rfl e
  rw [coefficient_derivative Q cert a e,split,pderiv_mul,map_add,map_mul,map_mul,fk,zero_mul,add_zero,df,map_prod]
  by_cases uniq : ∀w,BadAt c a w → w=v
  · have rest : (∏cl∈S,evAt a (F cl))=1 := by
      apply Finset.prod_eq_one; intro cl hc
      have ne := (Finset.mem_erase.mp hc).1
      obtain ⟨⟨w,p⟩,hbad⟩:=cl
      have hp : p≠patternAt a w := by
        intro eq; subst p; have e := uniq w hbad; subst w; exact ne rfl
      change evAt a (1+clauseViolation ⟨w,p⟩)=1
      rw [map_add,map_one,clause_value,if_neg hp,add_zero]
    rw [rest,mul_one]; by_cases hi : Incident e v
    · rw [if_pos hi,if_pos ⟨hi,uniq⟩]
    · rw [if_neg hi,if_neg (fun h=>hi h.1)]
  · obtain ⟨w,bw,ne⟩ : ∃w,BadAt c a w ∧ w≠v := by
      by_contra! hall; exact uniq hall
    let l : Clause c := ⟨⟨w,patternAt a w⟩,bw⟩
    have lm : l∈S := Finset.mem_erase.mpr ⟨fun h=>ne (congrArg (fun x : Clause c=>x.val.1) h),Finset.mem_univ _⟩
    have zz : evAt a (F l)=0 := by change evAt a (1+clauseViolation ⟨w,patternAt a w⟩)=_; rw [map_add,map_one,clause_value,if_pos rfl,CharTwo.add_self_eq_zero]
    rw [Finset.prod_eq_zero lm zz,mul_zero,if_neg (fun h=>uniq h.2)]

theorem coeff_is_bad_vertex_indicator {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (a : Edge t→Bool) (e : Edge t) :
    evAt a (Q e) = if ∃v,Incident e v ∧ BadAt c a v ∧ ∀w,BadAt c a w → w=v then 1 else 0 := by
  obtain ⟨v,hv⟩:=exists_bad_at odd a
  rw [coefficient_at_bad Q cert a e v hv]; congr 1; apply propext; constructor
  · rintro ⟨hi,hu⟩; exact ⟨v,hi,hv,hu⟩
  · rintro ⟨w,hi,_,hu⟩; have eq:=hu v hv; subst w; exact ⟨hi,hu⟩

end HypercubeCanonicalCoefficientsROABPObstruction

-- Source module: CubeEdgeCode
noncomputable section
open Classical MvPolynomial
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction

def Syndrome {t : ℕ} (a : Edge t→Bool) (v : Vertex t) : F2 := ∑i : IncidentEdge v,bitScalar (a i.val)

theorem parity_bad_count {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (a : Edge t→Bool) : (∑v,if BadAt c a v then (1:F2) else 0)=1 := by
  have E := congrArg (evAt a) (incidences_cancel (t:=t))
  have hz : (∑v,Syndrome a v)=0 := by simpa only [map_sum,map_zero,Syndrome,evAt,X,eval_X] using E
  have scalar : ∀x y : F2,(if x≠y then (1:F2) else 0)=x+y := by decide
  have h (v : Vertex t) : (if BadAt c a v then (1:F2) else 0)=Syndrome a v+c v := by
    have iff : BadAt c a v ↔ Syndrome a v≠c v := Iff.rfl
    by_cases h : BadAt c a v
    · rw [if_pos h,←scalar,if_pos (iff.mp h)]
    · rw [if_neg h,←scalar,if_neg (fun he=>h (iff.mpr he))]
  simp_rw [h]; rw [Finset.sum_add_distrib,hz,zero_add,odd]

theorem code_coefficient {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (a : Edge t→Bool) (e : Edge t) :
    evAt a (Q e) = if ∀v,¬Incident e v → Syndrome a v=c v then 1 else 0 := by
  rw [coeff_is_bad_vertex_indicator odd Q cert a e]; congr 1; apply propext; constructor
  · rintro ⟨v,hi,_,uniq⟩ w hn; by_contra h; exact hn (uniq w h ▸ hi)
  · intro exterior
    have only (v : Vertex t) (h : BadAt c a v) : Incident e v := by by_contra hn; exact h (exterior v hn)
    obtain ⟨v,hv⟩:=exists_bad_at odd a
    refine ⟨v,only v hv,hv,?_⟩; intro w hw; by_contra wd
    have hi := only v hv; have hj := only w hw
    have both : BadAt c a e.val.1 ∧ BadAt c a (otherEnd e) := by rcases hi with hl|hr <;> rcases hj with h|k <;> first | exact ⟨hl ▸ hv,k ▸ hw⟩ | exact ⟨h ▸ hw,hr ▸ hv⟩ | exact (wd (by grind)).elim
    have ne : e.val.1≠otherEnd e := by intro h; have b:=congrFun h e.val.2; simpa [otherEnd,e.property] using b
    have cl : Finset.univ.filter (BadAt c a)={e.val.1,otherEnd e} := by
      ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]; constructor
      · intro h; rcases only x h with h|h; exact .inl h.symm; exact .inr h.symm
      · rintro (rfl|rfl); exact both.1; exact both.2
    have h:=parity_bad_count odd a
    rw [←Finset.sum_filter,cl,Finset.sum_insert (by simpa using ne),Finset.sum_singleton,CharTwo.add_self_eq_zero] at h
    exact zero_ne_one h

end HypercubeCanonicalCoefficientsROABPObstruction

-- Source module: CubeSyndromeRouting
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def deltaV {α : Type*} (v : α) : α→F2 := fun x=>if x=v then 1 else 0

theorem double_zero {α : Type*} (f : α→F2) : f+f=0 := by funext x; exact CharTwo.add_self_eq_zero _

def boundaryMap (t : ℕ) : (Edge t→F2) →ₗ[F2] (Vertex t→F2) where
  toFun w v := ∑e : IncidentEdge v,w e.val
  map_add' x y := by funext v; simp [Finset.sum_add_distrib]
  map_smul' c x := by funext v; simp [Finset.mul_sum]

theorem boundary_single {t : ℕ} (e : Edge t) : boundaryMap t (deltaV e)=deltaV e.val.1+deltaV (otherEnd e) := by
  funext v
  change (∑i : IncidentEdge v,deltaV e i.val)=_
  rw [subtype_as_if (fun f : Edge t=>Incident f v) (deltaV e)]
  rw [Finset.sum_eq_single e]
  · by_cases hl : v=e.val.1 <;> by_cases hr : v=otherEnd e
    · exact ((two_ends e) (hl.symm.trans hr)).elim
    · subst v; simp [Incident,deltaV,(two_ends e),(two_ends e).symm]
    · subst v; simp [Incident,deltaV,(two_ends e),(two_ends e).symm]
    · simp [Incident,Ne.symm hl,Ne.symm hr,deltaV,hl,hr]
  · intro f _ h; simp [deltaV,h]
  · simp

def flip {t : ℕ} (v : Vertex t) (i : Fin t) := Function.update v i (!(v i))

theorem adjacent_boundary {t : ℕ} (v : Vertex t) (i : Fin t) : boundaryMap t (deltaV (edgeAt v i))=deltaV v+deltaV (flip v i) := by
  rw [boundary_single]; cases h : v i
  · have lo : Function.update v i false=v := by rw [←h,Function.update_eq_self]
    simp [edgeAt,otherEnd,lo,flip,h]
  · have hi : Function.update v i true=v := by rw [←h,Function.update_eq_self]
    simp [edgeAt,otherEnd,Function.update_idem,hi,flip,h,add_comm]

def pathConnected {t : ℕ} (v w : Vertex t) := ∃ f : Edge t→F2,boundaryMap t f=deltaV v+deltaV w

theorem route {t : ℕ} (v w : Vertex t) : pathConnected v w := by
  let diff (v : Vertex t) := Finset.univ.filter (fun i=>v i≠w i)
  suffices all : ∀k,∀v,(diff v).card=k → pathConnected v w by exact all _ v rfl
  intro k; induction k using Nat.strong_induction_on with | h k ih =>
    intro x hk; by_cases eq : x=w
    · subst x; exact ⟨0,by rw [map_zero,double_zero]⟩
    · have ex : ∃i,x i≠w i := by by_contra! he; exact eq (funext he)
      obtain ⟨i,hi⟩:=ex
      let y := flip x i
      have yi : y i=w i := by unfold y flip; rw [Function.update_self]; cases h : x i <;> cases g : w i <;> simp_all
      have less : diff y=(diff x).erase i := by
        ext j; by_cases jh : j=i
        · subst j; simp [diff,yi]
        · simp [diff,y,flip,jh]
      have small : (diff y).card<k := by rw [←hk,less]; exact Finset.card_erase_lt_of_mem (by simp [diff,hi])
      obtain ⟨f,hf⟩:=ih _ small y rfl
      refine ⟨deltaV (edgeAt x i)+f,?_⟩; rw [map_add,adjacent_boundary,hf]; change (deltaV x+deltaV y)+(deltaV y+deltaV w)=_
      calc _ = deltaV x+(deltaV y+deltaV y)+deltaV w := by ac_rfl
           _ = _ := by rw [double_zero,add_zero]

abbrev Exterior {t : ℕ} (e : Edge t) := {v : Vertex t // ¬Incident e v}
def project {t : ℕ} (e : Edge t) : (Edge t→F2) →ₗ[F2] (Exterior e→F2) where
  toFun f v := boundaryMap t f v.val
  map_add' x y := by funext v; simp
  map_smul' c x := by funext v; simp

theorem project_surj {t : ℕ} (e : Edge t) : Function.Surjective (project e) := by
  intro c; choose f hf using fun v : Exterior e=>route v.val e.val.1
  refine ⟨∑v,c v • f v,?_⟩; rw [map_sum]; funext u; simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  have base (v : Exterior e) : project e (f v) u = if v=u then 1 else 0 := by
    change boundaryMap t (f v) u.val=_; rw [hf]; have h : u.val≠e.val.1 := fun eq=>u.property (.inl eq.symm)
    by_cases eq : v=u
    · simp [eq,deltaV,h]
    · have ne : u.val≠v.val := fun e=>eq (Subtype.ext e.symm); simp [deltaV,h,ne,eq]
  simp_rw [base]; simp [mul_ite,Finset.sum_ite_eq']

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeCutTypes
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def colorGraph {t : ℕ} (col : Edge t→Bool) (b : Bool) : SimpleGraph (Vertex t) where
  Adj u v := u≠v ∧ ∃e,col e=b ∧ Incident e u ∧ Incident e v
  symm := ⟨fun u v ⟨ne,e,he,hu,hv⟩=>⟨ne.symm,e,he,hv,hu⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def cc {t : ℕ} (col : Edge t→Bool) (b : Bool) := Nat.card (colorGraph col b).ConnectedComponent

def mask {t : ℕ} (col : Edge t→Bool) (b : Bool) : (Edge t→F2) →ₗ[F2] (Edge t→F2) where
  toFun x e := if col e=b then x e else 0
  map_add' x y := by funext e; by_cases h : col e=b <;> simp [h]
  map_smul' c x := by funext e; by_cases h : col e=b <;> simp [h]

def side {t : ℕ} (e : Edge t) (col : Edge t→Bool) (b : Bool) := LinearMap.range ((project e).comp (mask col b))

def inter {t : ℕ} (e : Edge t) (col : Edge t→Bool) := side e col true ⊓ side e col false

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeFiberNeighbors
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

abbrev Component {t : ℕ} (col : Edge t→Bool) (b : Bool) := (colorGraph col b).ConnectedComponent

def cls {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) : Component col b := (colorGraph col b).connectedComponentMk v

def cells {t : ℕ} {col : Edge t→Bool} {b : Bool} (C : Component col b) : Finset (Vertex t) := Finset.univ.filter (fun v=>cls col b v=C)

def mix {t : ℕ} (col : Edge t→Bool) (v : Vertex t) := exterior (mono col true v) (mono col false v)

theorem mem_cells {t : ℕ} {col : Edge t→Bool} {b : Bool} {C : Component col b} {v : Vertex t} : v∈cells C ↔ cls col b v=C := by simp [cells]

theorem cls_mem {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) : v∈cells (cls col b v) := mem_cells.mpr rfl

theorem cells_nonempty {t : ℕ} {col : Edge t→Bool} {b : Bool} (C : Component col b) : (cells C).Nonempty := by obtain ⟨v,h⟩:=C.exists_rep; exact ⟨v,mem_cells.mpr h⟩

theorem flip_ne {t : ℕ} (v : Vertex t) (i : Fin t) : flip v i≠v := by intro h; have a:=congrFun h i; cases hn : v i <;> simp [flip,hn] at a

theorem flip_injective {t : ℕ} (v : Vertex t) : Function.Injective (flip v) := by
  intro i j h; by_contra ne; have a:=congrFun h i; cases hn : v i <;> simp [flip,ne,hn] at a

theorem flip_incident {t : ℕ} (v : Vertex t) (i : Fin t) : Incident (edgeAt v i) (flip v i) := by
  cases hn : v i
  · right; simp [otherEnd,edgeAt,flip,hn]
  · left; simp [edgeAt,flip,hn]

theorem flip_adj {t : ℕ} (col : Edge t→Bool) (v : Vertex t) (i : Fin t) : (colorGraph col (col (edgeAt v i))).Adj v (flip v i) :=
  ⟨(flip_ne v i).symm,edgeAt v i,rfl,edgeAt_incident v i,flip_incident v i⟩

theorem flip_same {t : ℕ} (col : Edge t→Bool) (v : Vertex t) (i : Fin t) (b : Bool) (h : col (edgeAt v i)=b) : cls col b (flip v i)=cls col b v := by
  subst b; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (flip_adj col v i)).symm

def dirs {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) := Finset.univ.filter (fun i : Fin t=>col (edgeAt v i)=b)

theorem count_dirs {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) : (dirs col b v).card+1≤(cells (cls col b v)).card := by
  let S:=cells (cls col b v)
  have sub : (dirs col b v).image (flip v) ⊆ S.erase v := by
    intro w hw; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
    exact Finset.mem_erase.mpr ⟨flip_ne _ _,mem_cells.mpr (flip_same col v i b (Finset.mem_filter.mp hi).2)⟩
  have h:=Finset.card_le_card sub; rw [Finset.card_image_of_injective _ (flip_injective _),Finset.card_erase_of_mem (cls_mem col b v)] at h
  have pos:=Finset.card_pos.mpr (cells_nonempty (cls col b v))
  change (dirs col b v).card≤(cells (cls col b v)).card-1 at h; omega

theorem dirs_sum {t : ℕ} (col : Edge t→Bool) (v : Vertex t) : (dirs col true v).card+(dirs col false v).card=t := by
  have h : dirs col true v=Finset.univ \ dirs col false v := by ext i; cases hi : col (edgeAt v i) <;> simp [dirs,hi]
  rw [h,Finset.card_sdiff]; simp only [Finset.card_univ,Fintype.card_fin,Finset.inter_univ]
  exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ (dirs col false v))

theorem large_if_pure {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) (h : mono col b v=true) : t+1≤(cells (cls col b v)).card := by
  have all : dirs col b v=Finset.univ := by ext i; simp [dirs,(of_decide_eq_true h) i]
  simpa [all] using count_dirs col b v

theorem edge_if_active {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) (act : 1<(cells (cls col b v)).card) : ∃i,col (edgeAt v i)=b := by
  have ex : ∃w∈cells (cls col b v),v≠w := by
    by_contra! h
    have sub : cells (cls col b v)⊆{v} := fun w hw=>Finset.mem_singleton.mpr (h w hw).symm
    have lim := Finset.card_le_card sub
    rw [Finset.card_singleton] at lim; omega
  obtain ⟨w,hw,ne⟩:=ex
  have conn : (colorGraph col b).Reachable v w := SimpleGraph.ConnectedComponent.eq.mp (mem_cells.mp hw).symm
  obtain ⟨w',e'⟩:=(SimpleGraph.mem_support _).mp (SimpleGraph.mem_support_of_reachable ne conn)
  obtain ⟨_,e,he,hi,_⟩:=e'; exact ⟨e.val.2,by rwa [edgeAt_unique hi]⟩

theorem small_active_mixed {t : ℕ} (ht : 7≤t) (col : Edge t→Bool) (b : Bool) (v : Vertex t) (lo : 1<(cells (cls col b v)).card) (hi : (cells (cls col b v)).card≤3) : mix col v=true := by
  obtain ⟨i,he⟩:=edge_if_active col b v lo
  have no (d : Bool) (h : mono col d v=true) : False := by
    have be:=((of_decide_eq_true h) i).symm.trans he; have bound:=large_if_pure col b v (be ▸ h); omega
  cases ha : mono col true v <;> cases hb : mono col false v <;> simp_all [mix,exterior]

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeComponentCredit
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def credit (s : ℕ) (m : Bool) : ℕ := if s=1 then 4 else if m then if s≤3 then 2 else 1 else 0

def mixedCells {t : ℕ} {col : Edge t→Bool} {b : Bool} (C : Component col b) := (cells C).filter (fun v=>mix col v=true)

theorem singleton_pure {t : ℕ} (col : Edge t→Bool) (b : Bool) (v : Vertex t) (h : (cells (cls col b v)).card=1) : mix col v=false := by
  have lim:=count_dirs col b v; rw [h] at lim
  have z : (dirs col b v).card=0 := by omega
  have h₁ : mono col (!b) v=true := by
    apply decide_eq_true; intro i
    have nm : i∉dirs col b v := by rw [Finset.card_eq_zero.mp z]; simp
    have ne : col (edgeAt v i)≠b := by simpa [dirs] using nm
    cases b <;> cases hi : col (edgeAt v i) <;> simp_all
  cases b <;> simp_all [mix,exterior]

theorem per_vertex {t : ℕ} (ht : 7≤t) (col : Edge t→Bool) (v : Vertex t) :
    credit (cells (cls col true v)).card (mix col v)+credit (cells (cls col false v)).card (mix col v)+cnt (mix col v)≤4 := by
  have ba:=count_dirs col true v; have bb:=count_dirs col false v; have sum:=dirs_sum col v
  have lo : t+2≤(cells (cls col true v)).card+(cells (cls col false v)).card := by omega
  cases hm : mix col v
  · simp [credit,cnt]; split_ifs <;> omega
  · have na : (cells (cls col true v)).card≠1 := fun g=>Bool.noConfusion ((singleton_pure col true v g).symm.trans hm)
    have nb : (cells (cls col false v)).card≠1 := fun g=>Bool.noConfusion ((singleton_pure col false v g).symm.trans hm)
    simp [credit,cnt,na,nb]; split_ifs <;> omega

theorem per_class {t : ℕ} (ht : 7≤t) (col : Edge t→Bool) (b : Bool) (C : Component col b)
    (large : 4≤(cells C).card → 4≤(mixedCells C).card) :
    4≤∑v∈cells C,credit (cells C).card (mix col v) := by
  have p:=Finset.card_pos.mpr (cells_nonempty C)
  by_cases one : (cells C).card=1
  · simp [credit,one]
  · by_cases small : (cells C).card≤3
    · have each (v) (hv : v∈cells C) : credit (cells C).card (mix col v)=2 := by
        have cl:=mem_cells.mp hv; have hm:=small_active_mixed ht col b v (by rw [cl]; omega) (by rw [cl]; exact small)
        simp [credit,one,hm,small]
      rw [Finset.sum_congr rfl each]; simp; omega
    · have eq : (∑v∈cells C,credit (cells C).card (mix col v))=(mixedCells C).card := by
        simp only [credit,if_neg one,if_neg small]; unfold mixedCells; exact Finset.sum_boole _ _
      rw [eq]; exact large (by omega)

theorem color_charge {t : ℕ} (ht : 7≤t) (col : Edge t→Bool) (b : Bool)
    (large : ∀C : Component col b,4≤(cells C).card → 4≤(mixedCells C).card) :
    4*cc col b≤∑v,credit (cells (cls col b v)).card (mix col v) := by
  letI : Fintype (Component col b):=Fintype.ofFinite _
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun C _=>per_class ht col b C (large C))
  have ident : (∑C : Component col b,∑v∈cells C,credit (cells C).card (mix col v))=(∑v,credit (cells (cls col b v)).card (mix col v)) := by
    have localSum (C : Component col b) : (∑v∈cells C,credit (cells C).card (mix col v))=(∑v,if cls col b v=C then credit (cells C).card (mix col v) else 0) := by rw [←Finset.sum_filter]; rfl
    simp_rw [localSum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _; simp
  rw [ident] at h; simpa [cc,Nat.card_eq_fintype_card,Nat.mul_comm] using h

theorem count_from_large {t : ℕ} (ht : 7≤t) (col : Edge t→Bool)
    (large : ∀b,∀C : Component col b,4≤(cells C).card → 4≤(mixedCells C).card) :
    4*(cc col true+cc col false)+mass (mix col)≤4*(2^t+1) := by
  have a:=color_charge ht col true (large true); have b:=color_charge ht col false (large false)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>per_vertex ht col v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,smul_eq_mul] at sum
  unfold mass; omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeLargeComponents
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def AvoidCut (t : ℕ) := ∀ (D : Finset (Vertex t)),D.card<t → ∀S : Finset (Vertex t),
  (∀v,v∈S → v∉D → ∀i : Fin t, flip v i∉D → flip v i∈S) →
  ∀u,u∈S → u∉D → ∀v,v∉D → v∈S

theorem four_mix {t : ℕ} (ht : 7≤t) (col : Edge t→Bool) (half : (∑e,cnt (col e))=(∑e,cnt (!(col e)))) : 4≤mass (mix col) := by
  have m:=mixed_cut (show 4≤t by omega) col half
  change 2^t≤t*mass (mix col) at m
  have base (n : ℕ) (h : 4≤n) : 3*n<2^n := by
    induction n,h using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  by_contra! u; have sm:=Nat.mul_le_mul_left t (show mass (mix col)≤3 by omega); have bb:=base t (by omega); omega

theorem mixed_count_all {t : ℕ} (col : Edge t→Bool) : (Finset.univ.filter (fun v=>mix col v=true)).card=mass (mix col) := by
  unfold mass; rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro v _; cases mix col v <;> rfl

theorem large_component {t : ℕ} (ht : 7≤t) (avoid : AvoidCut t) (col : Edge t→Bool)
    (half : (∑e,cnt (col e))=(∑e,cnt (!(col e)))) (b : Bool) (C : Component col b) (hc : 4≤(cells C).card) : 4≤(mixedCells C).card := by
  by_contra! few; let S:=cells C; let D:=mixedCells C
  have hd : D.card<t := by change (mixedCells C).card<t; omega
  by_cases whole : S=Finset.univ
  · have e : mixedCells C=Finset.univ.filter (fun v=>mix col v=true) := by unfold mixedCells; rw [show cells C=Finset.univ from whole]
    rw [e,mixed_count_all] at few; exact (Nat.not_lt.mpr (four_mix ht col half)) few
  · have xex : ∃v∈S,v∉D := by
      by_contra! incl; have le:=Finset.card_le_card (show S⊆D from incl); change (cells C).card≤(mixedCells C).card at le; omega
    obtain ⟨u,us,ud⟩:=xex
    have closed (v : Vertex t) (hv : v∈S) (hdv : v∉D) (i : Fin t) (_ : flip v i∉D) : flip v i∈S := by
      have cl:=mem_cells.mp hv
      have nomix : mix col v=false := by apply Bool.eq_false_of_not_eq_true; intro yes; exact hdv (Finset.mem_filter.mpr ⟨hv,yes⟩)
      obtain ⟨j,hj⟩:=edge_if_active col b v (by rw [cl]; omega)
      have one : mono col true v=true ∨ mono col false v=true := by
        cases ha : mono col true v <;> cases hb : mono col false v <;> simp_all [mix,exterior]
      have all (b' : Bool) (h : mono col b' v=true) : col (edgeAt v i)=b := by
        have f:=of_decide_eq_true h; exact (f i).trans ((f j).symm.trans hj)
      have onecol : col (edgeAt v i)=b := one.elim (all true) (all false)
      exact mem_cells.mpr ((flip_same col v i b onecol).trans cl)
    apply whole; apply Finset.eq_univ_of_forall; intro v
    by_cases inside : v∈D
    · exact (Finset.mem_filter.mp inside).1
    · exact avoid D hd S closed u us ud v inside

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeExteriorDimension
noncomputable section
open Classical
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem ext_dim {t : ℕ} (e : Edge t) : Module.finrank F2 (Exterior e→F2)+2=2^t := by
  have cardEnds : Fintype.card {v : Vertex t // Incident e v}=2 := by
    have h : Finset.univ.filter (Incident e)={e.val.1,otherEnd e} := by ext v; simp [Incident,eq_comm]
    rw [Fintype.card_subtype,h,Finset.card_insert_of_notMem (by simpa using two_ends e),Finset.card_singleton]
  have ht : 1≤t := by have :=e.val.2.isLt; omega
  have low : 2≤2^t := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ht
  rw [Module.finrank_pi,Fintype.card_subtype_compl,cardEnds]; simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; omega

theorem join_dimensions {t : ℕ} (e : Edge t) (col : Edge t→Bool)
    (h : ∀ b,Module.finrank F2 (Exterior e→F2)≤Module.finrank F2 (side e col b)+cc col b) :
    2^t+1≤cc col true+cc col false+3+Module.finrank F2 (inter e col) := by
  have a:=h true; have b:=h false; have d:=ext_dim e
  have eq:=Submodule.finrank_sup_add_finrank_inf_eq (side e col true) (side e col false)
  have top:=(side e col true⊔side e col false).finrank_le
  unfold inter; omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubePathSum
noncomputable section
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

/-- Repeated expansion of a finite linear transition, with the original
    dependent family of state spaces. No state paths are omitted or duplicated. -/
theorem path_contraction {F : Type*} [CommSemiring F] (n : ℕ) (V : Fin (n+1)→Type*) [∀i, Fintype (V i)]
    (edge : (i : Fin n) → V i.castSucc → V i.succ → F) (value : (i : Fin (n+1)) → V i → F)
    (rec : ∀ (i : Fin n) (s : V i.castSucc), value i.castSucc s = ∑ t, edge i s t * value i.succ t)
    (init : V 0 → F) :
    (∑ p : (i : Fin (n+1)) → V i, init (p 0) * (∏ i : Fin n, edge i (p i.castSucc) (p i.succ)) * value (Fin.last n) (p (Fin.last n))) =
    ∑ s, init s * value 0 s := by
  classical
  induction n with
  | zero =>
    let e : ((i : Fin 1) → V i) ≃ V 0 := ⟨fun p => p 0,fun s => Fin.cases s (fun i => Fin.elim0 i),
      fun p => by funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; rfl,fun _ => rfl⟩
    apply Fintype.sum_equiv e; intro p; change _ = init (p 0) * value 0 (p 0); simp
  | succ n ih =>
    let V' (i : Fin (n+1)) := V i.succ
    let edge' (i : Fin n) : V' i.castSucc → V' i.succ → F := edge i.succ
    let val' (i : Fin (n+1)) : V' i → F := value i.succ
    have rec' (i : Fin n) (s : V' i.castSucc) : val' i.castSucc s = ∑ t, edge' i s t * val' i.succ t := rec i.succ s
    let G (p : (i : Fin (n+2)) → V i) := init (p 0) * (∏ i : Fin (n+1), edge i (p i.castSucc) (p i.succ)) * value (Fin.last (n+1)) (p (Fin.last (n+1)))
    let f (s : V 0) (p : (i : Fin (n+1)) → V' i) :=
      (init s * edge 0 s (p 0)) * (∏ i : Fin n, edge' i (p i.castSucc) (p i.succ)) * val' (Fin.last n) (p (Fin.last n))
    have hG (s : V 0) (p : (i : Fin (n+1)) → V' i) : G (Fin.cons s p) = f s p := by
      unfold G f; rw [Fin.prod_univ_succ]; dsimp only [Fin.cons_zero,Fin.cons_succ,edge',val']
      change init s * (edge 0 s (p 0) * (∏ i : Fin n, edge i.succ (p i.castSucc) (p i.succ))) * value (Fin.last n).succ (p (Fin.last n)) = _
      rw [←mul_assoc]
    calc (∑ p, G p) = ∑ z : (V 0 × ((i : Fin (n+1)) → V' i)), f z.1 z.2 := by
           symm; apply Fintype.sum_equiv (Fin.consEquiv V); intro z; exact (hG z.1 z.2).symm
         _ = ∑ s : V 0, ∑ p, f s p := Fintype.sum_prod_type _
         _ = ∑ s : V 0, ∑ t, (init s * edge 0 s t) * val' 0 t := by
           apply Finset.sum_congr rfl; intro s _; exact ih V' edge' val' rec' (fun t => init s * edge 0 s t)
         _ = _ := by
           apply Finset.sum_congr rfl; intro s _
           rw [show value 0 s = ∑ t, edge 0 s t * val' 0 t from rec 0 s, Finset.mul_sum]
           apply Finset.sum_congr rfl; intro t _; exact mul_assoc ..

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeLayerEvaluation
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def layers {t W : ℕ} (A : ROABP t W) (a : Edge t→F2) (i : Fin (EdgeCount t)) : Matrix (Fin W) (Fin W) F2 :=
  fun s u=>(A.transition i s u).eval (a (A.order i))

def layerList {t W : ℕ} (A : ROABP t W) (a : Edge t→F2) := List.ofFn (layers A a)

theorem eval_pathValue {t W : ℕ} (A : ROABP t W) (a : Edge t→F2) (p : ROAPath t W) :
    MvPolynomial.eval a (pathValue A p)=∏i : Fin (EdgeCount t),layers A a i (p i.castSucc) (p i.succ) := by
  unfold pathValue; rw [map_prod]; apply Finset.prod_congr rfl; intro i _
  have idh : (MvPolynomial.eval a).comp MvPolynomial.C=RingHom.id F2 := by ext x; simp
  rw [Polynomial.hom_eval₂,idh,Polynomial.eval₂_id]; simp [layers,X]

theorem eval_product {t W : ℕ} (A : ROABP t W) (a : Edge t→F2) {q : Poly t} (h : ROABPComputes A q) :
    MvPolynomial.eval a q=(layerList A a).prod A.source A.sink := by
  let L:=layerList A a
  have len : L.length=EdgeCount t := by simp [L,layerList]
  let value (i : Fin (EdgeCount t+1)) (s : Fin W) := (L.drop i.val).prod s A.sink
  let init (s : Fin W) : F2 := if s=A.source then 1 else 0
  have stepRec (i : Fin (EdgeCount t)) (s : Fin W) : value i.castSucc s=∑u,layers A a i s u*value i.succ u := by
    have ok : i.val<L.length := by rw [len]; exact i.isLt
    change (L.drop i.val).prod s A.sink=_
    rw [List.drop_eq_getElem_cons ok,List.prod_cons,Matrix.mul_apply]
    have li : L[i.val]=layers A a i := List.getElem_ofFn _
    rw [li]; rfl
  have last (s : Fin W) : value (Fin.last (EdgeCount t)) s=if s=A.sink then 1 else 0 := by simp [value,List.drop_eq_nil_of_le len.le,Matrix.one_apply]
  have main:=path_contraction (F:=F2) (EdgeCount t) (fun _=>Fin W) (layers A a) value stepRec init
  have beginSum : (∑s,init s*value 0 s)=L.prod A.source A.sink := by simp [init,value,ite_mul]
  rw [←beginSum,←main]; unfold ROABPComputes at h; rw [h,map_sum]; apply Finset.sum_congr rfl; intro p _
  rw [last]; by_cases h₀ : p 0=A.source <;> by_cases h₁ : p (Fin.last (EdgeCount t))=A.sink <;> simp [init,h₀,h₁,eval_pathValue]

def prefixColor {t W : ℕ} (A : ROABP t W) (k : ℕ) (e : Edge t) : Bool := decide ((A.order.symm e).val<k)

def splice {t : ℕ} (col : Edge t→Bool) (a b : Edge t→F2) : Edge t→F2 := fun e=>if col e then a e else b e

theorem split_product {t W : ℕ} (A : ROABP t W) (k : ℕ) (a b : Edge t→F2) {q : Poly t} (h : ROABPComputes A q) :
    MvPolynomial.eval (splice (prefixColor A k) a b) q =
      ∑s : Fin W,((layerList A a).take k).prod A.source s * ((layerList A b).drop k).prod s A.sink := by
  let F:=splice (prefixColor A k) a b
  have sameL : (layerList A F).take k=(layerList A a).take k := by
    apply List.ext_getElem
    · simp [layerList]
    · intro j hj hj'; have jm : j<k ∧ j<EdgeCount t := by simpa [layerList] using hj
      simp only [layerList,List.getElem_take,List.getElem_ofFn]; ext u v; simp [layers,F,splice,prefixColor,jm.1]
  have sameR : (layerList A F).drop k=(layerList A b).drop k := by
    apply List.ext_getElem
    · simp [layerList]
    · intro j hj hj'; have jm : ¬k+j<k := by omega
      simp only [layerList,List.getElem_drop,List.getElem_ofFn]; ext u v; simp [layers,F,splice,prefixColor,jm]
  rw [eval_product A _ h]; change (layerList A F).prod A.source A.sink=_
  conv_lhs => rw [←List.take_append_drop k (layerList A F),List.prod_append,Matrix.mul_apply]
  rw [sameL,sameR]

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeIdentityMinor
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem scalar_code {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (a : Edge t→F2) (e : Edge t) :
    MvPolynomial.eval a (Q e) = if project e a=(fun v=>c v.val) then 1 else 0 := by
  let bits (f : Edge t):= decide (a f=1)
  have bit : ∀z : F2,bitScalar (decide (z=1))=z := by decide
  have val : (fun i=>bitScalar (bits i))=a := by funext i; exact bit _
  have h:=code_coefficient odd Q cert bits e; unfold evAt at h; rw [val] at h
  have same (v : Vertex t) : Syndrome bits v=boundaryMap t a v := by unfold Syndrome; simp_rw [show ∀i,bitScalar (bits i)=a i from fun i=>bit _]; rfl
  simp_rw [same] at h; rw [h]; congr 1; apply propext; constructor
  · intro hh; funext u; exact hh u.val u.property
  · intro hh v hv; exact congrFun hh ⟨v,hv⟩

theorem mask_partition {t : ℕ} (col : Edge t→Bool) (a : Edge t→F2) : mask col true a+mask col false a=a := by funext f; cases h : col f <;> simp [mask,h]

theorem characteristic_minor {t : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (e : Edge t) (col : Edge t→Bool) :
    ∃ L R : inter e col→(Edge t→F2), ∀i j : inter e col,
      MvPolynomial.eval (mask col true (L i)+mask col false (R j)) (Q e) = if i=j then 1 else 0 := by
  obtain ⟨a,ha⟩:=project_surj e (fun u=>c u.val)
  have left (i : inter e col) : ∃x,project e (mask col true x) = i.val := i.property.1
  have right (i : inter e col) : ∃x,project e (mask col false x) = i.val := i.property.2
  choose l hl using left; choose r hr using right
  refine ⟨fun i=>a+l i,fun j=>a+r j,?_⟩; intro i j; rw [scalar_code odd Q cert]
  have key : project e (mask col true (a+l i)+mask col false (a+r j))=project e a+(i.val+j.val) := by
    have base : project e (mask col true a)+project e (mask col false a)=project e a := by rw [←map_add,mask_partition]
    simp only [map_add,hl,hr]
    calc _ = (project e (mask col true a)+project e (mask col false a))+(i.val+j.val) := by ac_rfl
         _ = _ := by rw [base]
  rw [key,ha]; congr 1; apply propext; constructor
  · intro h; have z : i.val+j.val=0 := add_left_cancel (h.trans (add_zero _).symm)
    apply Subtype.ext; calc i.val = i.val+(j.val+j.val) := by rw [double_zero,add_zero]
                           _ = j.val := by rw [←add_assoc,z,zero_add]
  · rintro rfl; rw [double_zero,add_zero]

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeWidthFromCode
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem splice_masks {t : ℕ} (col : Edge t→Bool) (a b : Edge t→F2) : splice col a b=mask col true a+mask col false b := by
  funext f; cases h : col f <;> simp [splice,mask,h]

theorem width_from_code {t W : ℕ} {c : Vertex t→F2} (odd : OddCharge t c) (Q : Edge t→Poly t) (cert : BoolCertificate c Q) (e : Edge t) (A : ROABP t W) (hc : ROABPComputes A (Q e)) (k : ℕ) :
    2^Module.finrank F2 (inter e (prefixColor A k))≤W := by
  let col:=prefixColor A k
  let I:=↥(inter e col)
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨l,r,h⟩:=characteristic_minor odd Q cert e col
  let L : Matrix I (Fin W) F2 := fun i s=>((layerList A (l i)).take k).prod A.source s
  let R : Matrix (Fin W) I F2 := fun s j=>((layerList A (r j)).drop k).prod s A.sink
  have prod : L*R=1 := by
    ext i j; rw [Matrix.mul_apply,Matrix.one_apply]; change (∑s : Fin W,((layerList A (l i)).take k).prod A.source s * ((layerList A (r j)).drop k).prod s A.sink)=_
    rw [←split_product A k (l i) (r j) hc,splice_masks]; exact h i j
  have dim := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  rw [prod,Matrix.rank_one,Fintype.card_fin] at dim
  have card : Fintype.card I=2^Module.finrank F2 I := by simpa [F2] using Module.card_fintype (Module.finBasis F2 I)
  rwa [card] at dim

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeBalancedPrefix
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem twice_edges {t : ℕ} : 2*EdgeCount t=t*2^t := by
  have h:=regular_sum (t:=t) (fun _=>1)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,smul_eq_mul,Nat.mul_one,Nat.mul_comm 2] using h

theorem exists_half {t W : ℕ} (ht : 2≤t) (A : ROABP t W) : ∃k,(∑e,cnt (prefixColor A k e))=(∑e,cnt (!(prefixColor A k e))) := by
  obtain ⟨s,rfl⟩ : ∃s,t=s+2 := ⟨t-2,by omega⟩
  let k:=(s+2)*2^s
  have eq : EdgeCount (s+2)=k+k := by
    have hh:=twice_edges (t:=s+2); rw [pow_succ,pow_succ] at hh
    have rhs : (s+2)*(2^s*2*2)=4*k := by unfold k; ring
    rw [rhs] at hh; omega
  have pos : 0<k := by dsimp [k]; positivity
  let cut : Fin (EdgeCount (s+2)) := ⟨k,by omega⟩
  let col:=prefixColor A k
  have count : (∑e,cnt (col e))=k := by
    rw [←A.order.sum_comp (fun e=>cnt (col e))]
    have per (i : Fin (EdgeCount (s+2))) : cnt (col (A.order i))=if i<cut then 1 else 0 := by
      simp [col,prefixColor,cnt,cut,Fin.lt_def]
    have interval : Finset.univ.filter (fun i=>i<cut)=Finset.Iio cut := by ext i; simp
    simp_rw [per]; rw [Finset.sum_boole,interval,Fin.card_Iio]; rfl
  have all : (∑e,cnt (col e))+(∑e,cnt (!(col e)))=EdgeCount (s+2) := by
    rw [←Finset.sum_add_distrib]; calc
      _ = ∑ _ : Edge (s+2),1 := Finset.sum_congr rfl (fun e _=>by cases col e <;> rfl)
      _ = _ := by simp
  exact ⟨k,by change (∑e,cnt (col e))=(∑e,cnt (!(col e))); omega⟩

theorem from_rank {t W r M a b : ℕ} (hm : 2^t≤t*M) (hc : 4*(a+b)+M≤4*(2^t+1))
    (hr : 2^t+1≤a+b+3+r) (hw : 2^r≤W) : WidthLowerBound t W := by
  have upper : M≤4*r+12 := by omega
  have bnd:=hm.trans (Nat.mul_le_mul_left t upper)
  have eb : 2^t≤r*(4*t)+12*t := bnd.trans_eq (by ring)
  have expBnd : 2^t-12*t≤r*(4*t) := by omega
  unfold WidthLowerBound; calc
    2^(2^t-12*t) ≤ 2^(r*(4*t)) := Nat.pow_le_pow_right (by decide) expBnd
    _ = (2^r)^(4*t) := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hw _

theorem width_small {t W : ℕ} (ht₀ : 2≤t) (ht : t<7) (hw : 0<W) : WidthLowerBound t W := by
  have zero : 2^t-12*t=0 := by interval_cases t <;> decide
  simpa [WidthLowerBound,zero] using (Nat.succ_le_of_lt (pow_pos hw (4*t)))

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeAssemble
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem assemble (avoid : ∀t,7≤t→AvoidCut t)
    (span : ∀ {t : ℕ} (e : Edge t) (col : Edge t→Bool) (b : Bool),
      Module.finrank F2 (Exterior e→F2)≤Module.finrank F2 (side e col b)+cc col b) : CandidateTheorem := by
  intro t ht c odd; refine ⟨source_correct c odd,?_⟩; intro Q cert e W pos abp
  by_cases high : 7≤t
  · obtain ⟨A,hA⟩:=abp; obtain ⟨k,half⟩:=exists_half ht A; let col:=prefixColor A k
    have m : 2^t≤t*mass (mix col):=mixed_cut (show 4≤t by omega) col half
    have h := count_from_large high col (large_component high (avoid t high) col half)
    have dim := join_dimensions e col (span e col)
    have w : 2^Module.finrank F2 (inter e col)≤W := width_from_code odd Q cert e A hA k
    exact @from_rank t W (Module.finrank F2 (inter e col)) (mass (mix col)) (cc col true) (cc col false) m h dim w
  · exact width_small ht (by omega) pos

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeVertexMass
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem mass_zero_iff {n : ℕ} (D : Vertex n → Bool) :
    mass D = 0 ↔ ∀ v, D v = false := by
  constructor
  · intro h v
    have hv : cnt (D v) ≤ mass D := by
      change cnt (D v) ≤ ∑ x : Vertex n, cnt (D x)
      exact Finset.single_le_sum
        (fun x _ => Nat.zero_le (cnt (D x))) (Finset.mem_univ v)
    rw [h] at hv
    cases hD : D v <;> simp [cnt, hD] at hv ⊢
  · intro h
    simp [mass, h, cnt]

theorem dimension_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ]
      omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeVertexCrossing
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem common_survivor {n : ℕ} (D₀ D₁ : Vertex n → Bool)
    (hbound : mass D₀ + mass D₁ ≤ n) :
    ∃ w : Vertex n, D₀ w = false ∧ D₁ w = false := by
  by_contra hn
  have hnot := hn
  have hpoint (w : Vertex n) : 1 ≤ cnt (D₀ w) + cnt (D₁ w) := by
    cases hD₀ : D₀ w <;> cases hD₁ : D₁ w
    · exact False.elim (hnot ⟨w, hD₀, hD₁⟩)
    · simp [cnt, hD₀, hD₁]
    · simp [cnt, hD₀, hD₁]
    · simp [cnt, hD₀, hD₁]
  have hcard : 2^n ≤ mass D₀ + mass D₁ := by
    calc
      2^n = ∑ _ : Vertex n, 1 := by simp [Fintype.card_fun]
      _ ≤ ∑ w : Vertex n, (cnt (D₀ w) + cnt (D₁ w)) :=
        Finset.sum_le_sum (fun w _ => hpoint w)
      _ = mass D₀ + mass D₁ := by
        unfold mass
        rw [Finset.sum_add_distrib]
  have hpow := dimension_lt_two_pow n
  omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeVertexConnectivity
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

def vertexFlip {n : ℕ} (u v : Vertex n) : Prop :=
  ∃ i : Fin n, Function.update u i (!u i) = v

def safeFlip {n : ℕ} (D : Vertex n → Bool) (u v : Vertex n) : Prop :=
  vertexFlip u v ∧ D u = false ∧ D v = false

def SafeReach {n : ℕ} (D : Vertex n → Bool) (u v : Vertex n) : Prop :=
  Relation.ReflTransGen (safeFlip D) u v

theorem vertexFlip_cons {n : ℕ} {b : Bool} {u v : Vertex n}
    (h : vertexFlip u v) :
    vertexFlip (Fin.cons b u) (Fin.cons b v) := by
  rcases h with ⟨i, hi⟩
  refine ⟨i.succ, ?_⟩
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hne : (0 : Fin (n+1)) ≠ i.succ := by
      intro h
      exact Fin.succ_ne_zero i h.symm
    simp [Function.update, hne]
  · have q := congrFun hi k
    simpa [Function.update] using q

theorem safeReach_cons {n : ℕ} {D : Vertex (n+1) → Bool} {b : Bool}
    {u v : Vertex n}
    (h : SafeReach (fun w => D (Fin.cons b w)) u v) :
    SafeReach D (Fin.cons b u) (Fin.cons b v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a c hpath hedge ih =>
      apply Relation.ReflTransGen.tail ih
      exact ⟨vertexFlip_cons hedge.1, hedge.2.1, hedge.2.2⟩
theorem vertexFlip_cross {n : ℕ} (w : Vertex n) :
    vertexFlip (Fin.cons false w) (Fin.cons true w) := by
  refine ⟨0, ?_⟩
  simpa [vertexFlip, update_zero] using
    (update_zero (x := false) (y := true) w)

theorem safeReach_cross {n : ℕ} {D : Vertex (n+1) → Bool}
    {w : Vertex n}
    (h₀ : D (Fin.cons false w) = false)
    (h₁ : D (Fin.cons true w) = false) :
    SafeReach D (Fin.cons false w) (Fin.cons true w) := by
  apply Relation.ReflTransGen.single
  exact ⟨vertexFlip_cross w, h₀, h₁⟩
theorem vertexFlip_symm {n : ℕ} {u v : Vertex n} (h : vertexFlip u v) :
    vertexFlip v u := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    have q := congrFun hi i
    cases hu : u i <;> cases hvi : v i <;>
      simp_all [Function.update, hu, hvi]
  · have hv : u j = v j := by
      have q := congrFun hi j
      simpa [Function.update, hj] using q
    simp [Function.update, hj, hv]

theorem safeFlip_symm {n : ℕ} {D : Vertex n → Bool} {u v : Vertex n}
    (h : safeFlip D u v) : safeFlip D v u := by
  exact ⟨vertexFlip_symm h.1, h.2.2, h.2.1⟩

theorem safeReach_symm {n : ℕ} {D : Vertex n → Bool} {u v : Vertex n}
    (h : SafeReach D u v) : SafeReach D v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hpath hedge ih =>
      exact (Relation.ReflTransGen.single (safeFlip_symm hedge)).trans ih

theorem safeReach_cross' {n : ℕ} {D : Vertex (n+1) → Bool}
    {w : Vertex n}
    (h₀ : D (Fin.cons false w) = false)
    (h₁ : D (Fin.cons true w) = false) :
    SafeReach D (Fin.cons true w) (Fin.cons false w) :=
  safeReach_symm (safeReach_cross h₀ h₁)
def vertexTail {n : ℕ} (v : Vertex (n+1)) : Vertex n := fun i => v i.succ

theorem cons_tail {n : ℕ} (v : Vertex (n+1)) :
    Fin.cons (v 0) (vertexTail v) = v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem safeReach_zero {D : Vertex 0 → Bool} {u v : Vertex 0}
    (hu : D u = false) (hv : D v = false) : SafeReach D u v := by
  have h : u = v := Subsingleton.elim _ _
  subst v
  exact Relation.ReflTransGen.refl

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeVertexDeletion
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem cube_complement_connected {n : ℕ} (D : Vertex n → Bool)
    (hD : mass D < n) {u v : Vertex n}
    (hu : D u = false) (hv : D v = false) : SafeReach D u v := by
  induction n with
  | zero => omega
  | succ n ih =>
      let D₀ : Vertex n → Bool := fun w => D (Fin.cons false w)
      let D₁ : Vertex n → Bool := fun w => D (Fin.cons true w)
      have hsum : mass D₀ + mass D₁ = mass D := by
        change mass (slice D false) + mass (slice D true) = mass D
        exact (mass_succ D).symm
      have htotal : mass D₀ + mass D₁ ≤ n := by omega
      have hm0 : mass D₀ ≤ n := by omega
      have hm1 : mass D₁ ≤ n := by omega
      by_cases h0 : mass D₀ = n
      · have h1 : mass D₁ = 0 := by omega
        have good1 : ∀ w, D₁ w = false := (mass_zero_iff D₁).mp h1
        have toNorm (x : Vertex (n+1)) (hx : D x = false) :
            SafeReach D x (Fin.cons true (vertexTail x)) := by
          rw [(cons_tail x).symm]
          cases hb : x 0
          · have hx' : D (Fin.cons false (vertexTail x)) = false := by
              have q := hx
              rw [← cons_tail x] at q
              rw [hb] at q
              exact q
            exact safeReach_cross hx' (good1 (vertexTail x))
          · exact Relation.ReflTransGen.refl
        have hu1 : D (Fin.cons true (vertexTail u)) = false :=
          good1 (vertexTail u)
        have hv1 : D (Fin.cons true (vertexTail v)) = false :=
          good1 (vertexTail v)
        have center : SafeReach D (Fin.cons true (vertexTail u))
            (Fin.cons true (vertexTail v)) := by
          apply safeReach_cons
          by_cases hn : n = 0
          · subst n
            exact safeReach_zero hu1 hv1
          · exact ih (fun w => D (Fin.cons true w))
              (by simpa [D₁] using (show mass D₁ < n by omega))
              (u := vertexTail u) (v := vertexTail v) hu1 hv1
        exact (toNorm u hu).trans (center.trans (safeReach_symm (toNorm v hv)))
      · by_cases h1 : mass D₁ = n
        · have h0z : mass D₀ = 0 := by omega
          have good0 : ∀ w, D₀ w = false := (mass_zero_iff D₀).mp h0z
          have toNorm (x : Vertex (n+1)) (hx : D x = false) :
              SafeReach D x (Fin.cons false (vertexTail x)) := by
            rw [(cons_tail x).symm]
            cases hb : x 0
            · exact Relation.ReflTransGen.refl
            · have hx' : D (Fin.cons true (vertexTail x)) = false := by
                have q := hx
                rw [← cons_tail x] at q
                rw [hb] at q
                exact q
              exact safeReach_cross' (good0 (vertexTail x)) hx'
          have hu0 : D (Fin.cons false (vertexTail u)) = false :=
            good0 (vertexTail u)
          have hv0 : D (Fin.cons false (vertexTail v)) = false :=
            good0 (vertexTail v)
          have center : SafeReach D (Fin.cons false (vertexTail u))
              (Fin.cons false (vertexTail v)) := by
            apply safeReach_cons
            by_cases hn : n = 0
            · subst n
              exact safeReach_zero hu0 hv0
            · exact ih (fun w => D (Fin.cons false w))
                (by simpa [D₀] using (show mass D₀ < n by omega))
                (u := vertexTail u) (v := vertexTail v) hu0 hv0
          exact (toNorm u hu).trans (center.trans (safeReach_symm (toNorm v hv)))
        · have hm0lt : mass D₀ < n := by omega
          have hm1lt : mass D₁ < n := by omega
          have hcross := common_survivor D₀ D₁ htotal
          rcases hcross with ⟨w, hw₀, hw₁⟩
          have toAnchor (x : Vertex (n+1)) (hx : D x = false) :
              SafeReach D x (Fin.cons false w) := by
            have hxcons : x = Fin.cons (x 0) (vertexTail x) := (cons_tail x).symm
            rw [hxcons]
            cases hb : x 0
            · have hxtail : D (Fin.cons false (vertexTail x)) = false := by
                have q := hx
                rw [hxcons] at q
                rw [hb] at q
                exact q
              exact safeReach_cons
                (ih D₀ (by simpa [D₀] using hm0lt)
                  (u := vertexTail x) (v := w) hxtail hw₀)
            · have hxtail : D (Fin.cons true (vertexTail x)) = false := by
                have q := hx
                rw [hxcons] at q
                rw [hb] at q
                exact q
              exact (safeReach_cons
                (ih D₁ (by simpa [D₁] using hm1lt)
                  (u := vertexTail x) (v := w) hxtail hw₁)).trans
                  (safeReach_cross' hw₀ hw₁)
          exact (toAnchor u hu).trans (safeReach_symm (toAnchor v hv))

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeVertexAvoidance
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

theorem cube_deletion_mass_card {n : ℕ} (D : Finset (Vertex n)) :
    mass (fun v => if v ∈ D then true else false) = D.card := by
  have hcard : (Finset.univ.filter (fun v : Vertex n => v ∈ D)).card =
      mass (fun v => if v ∈ D then true else false) := by
    unfold mass
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ D <;> simp [hv, cnt]
  have heq : Finset.univ.filter (fun v : Vertex n => v ∈ D) = D := by
    ext v
    simp
  rw [heq] at hcard
  exact hcard.symm

theorem cube_deletion_closed_set {n : ℕ} (D : Finset (Vertex n))
    (hD : D.card < n) (S : Finset (Vertex n))
    (hclosed : ∀ x, x ∈ S → x ∉ D → ∀ i : Fin n,
      flip x i ∉ D → flip x i ∈ S)
    {u v : Vertex n} (huS : u ∈ S) (huD : u ∉ D)
    (hvD : v ∉ D) : v ∈ S := by
  let del : Vertex n → Bool := fun x => decide (x ∈ D)
  have hmass : mass del = D.card := by
    simpa [del] using cube_deletion_mass_card D
  have hu : del u = false := by simp [del, huD]
  have hv : del v = false := by simp [del, hvD]
  have path := cube_complement_connected del (by rw [hmass]; exact hD) hu hv
  have propagate : ∀ {x y : Vertex n}, SafeReach del x y → x ∈ S → y ∈ S := by
    intro x y hpath
    induction hpath with
    | refl => intro hx; exact hx
    | @tail b c hpath hstep ih =>
        intro hx
        have hbS : b ∈ S := ih hx
        rcases hstep.1 with ⟨i, hflip⟩
        have hflipEq : flip b i = c := by simpa [flip] using hflip
        have hbD : b ∉ D := by simpa [del] using hstep.2.1
        have hcD : flip b i ∉ D := by
          rw [hflipEq]
          simpa [del] using hstep.2.2
        have hcS := hclosed b hbS hbD i hcD
        simpa [hflipEq] using hcS
  exact propagate path huS

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeColorRank
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

/-- Every pair of vertices in one color component has its difference in that
color's unprojected incidence image. -/
theorem delta_pair_mem_color_range {t : ℕ} (col : Edge t → Bool) (b : Bool)
    {u v : Vertex t} (h : (colorGraph col b).Reachable u v) :
    deltaV u + deltaV v ∈ LinearMap.range ((boundaryMap t).comp (mask col b)) := by
  rcases h with ⟨p⟩
  induction p with
  | nil =>
      rw [double_zero]
      exact (LinearMap.range _).zero_mem
  | @cons a c z hadj tail ih =>
      rcases hadj with ⟨hne, hex⟩
      obtain ⟨edge, he, ha, hc⟩ := hex
      have heq : boundaryMap t (deltaV edge) = deltaV a + deltaV c := by
        rw [boundary_single]
        rcases ha with ha | ha <;> rcases hc with hc | hc
        · subst a; subst c; exact (hne rfl).elim
        · subst a; subst c; rfl
        · subst a; subst c; simp [otherEnd, add_comm]
        · subst a; subst c; exact (hne rfl).elim
      have hmask : mask col b (deltaV edge) = deltaV edge := by
        ext f
        by_cases hf : f = edge
        · subst f
          simp [mask, he]
        · simp [mask, hf, deltaV]
      rcases ih with ⟨x, hx⟩
      refine ⟨deltaV edge + x, ?_⟩
      change boundaryMap t (mask col b (deltaV edge + x)) = deltaV a + deltaV z
      rw [map_add, hmask]
      rw [map_add, heq]
      change boundaryMap t (mask col b x) = _ at hx
      rw [hx]
      funext w
      calc
        (deltaV a + deltaV c + (deltaV c + deltaV z)) w =
            deltaV a w + ((deltaV c w + deltaV c w) + deltaV z w) := by simp [add_assoc]
        _ = (deltaV a + deltaV z) w := by rw [CharTwo.add_self_eq_zero]; simp

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeColorSpan
noncomputable section
open Classical
open scoped BigOperators
namespace HypercubeCanonicalCoefficientsROABPObstruction.Cut

variable {t : ℕ} (e : Edge t) (col : Edge t → Bool) (b : Bool)

private noncomputable def componentRoot
    (C : (colorGraph col b).ConnectedComponent) : Vertex t :=
  Classical.choose (Quot.exists_rep C)

private theorem componentRoot_spec (C : (colorGraph col b).ConnectedComponent) :
    (colorGraph col b).connectedComponentMk (componentRoot col b C) = C :=
  Classical.choose_spec (Quot.exists_rep C)

private def exteriorDelta (v : Vertex t) : Exterior e → F2 := fun w => deltaV v w.val

private def rootSpan : Submodule F2 (Exterior e → F2) :=
  Submodule.span F2 (Set.range (fun C : (colorGraph col b).ConnectedComponent =>
    exteriorDelta e (componentRoot col b C)))

/-- The exterior function space is spanned by one color incidence space and
one root delta for each connected component of that color. -/
theorem finrank_exterior_le_side_add_cc :
    Module.finrank F2 (Exterior e → F2) ≤
      Module.finrank F2 (side e col b) + cc col b := by
  let R := rootSpan e col b
  let S := side e col b ⊔ R
  have hpair (v : Exterior e) :
      exteriorDelta e v.val + exteriorDelta e (componentRoot col b
        ((colorGraph col b).connectedComponentMk v.val)) ∈ side e col b := by
    let C := (colorGraph col b).connectedComponentMk v.val
    have hr : (colorGraph col b).Reachable (componentRoot col b C) v.val :=
      SimpleGraph.ConnectedComponent.exact
        ((componentRoot_spec col b C).trans rfl)
    obtain ⟨x, hx⟩ := delta_pair_mem_color_range col b hr
    refine ⟨x, ?_⟩
    ext w
    change boundaryMap t (mask col b x) w.val = _
    change (boundaryMap t ∘ₗ mask col b) x = _ at hx
    have hfun := congrFun hx w.val
    change boundaryMap t (mask col b x) w.val =
      (deltaV (componentRoot col b C) + deltaV v.val) w.val at hfun
    simpa [exteriorDelta, add_comm] using hfun
  have hdelta (v : Exterior e) : exteriorDelta e v.val ∈ S := by
    let C := (colorGraph col b).connectedComponentMk v.val
    have hroot : exteriorDelta e (componentRoot col b C) ∈ R :=
      Submodule.subset_span ⟨C, rfl⟩
    have hp := hpair v
    have hadd := Submodule.add_mem_sup hp hroot
    have hzero := double_zero (exteriorDelta e (componentRoot col b C))
    have hrootEq : componentRoot col b
        ((colorGraph col b).connectedComponentMk v.val) =
          componentRoot col b C := rfl
    rw [hrootEq] at hadd
    have hsum : (exteriorDelta e v.val +
        exteriorDelta e (componentRoot col b C)) +
        exteriorDelta e (componentRoot col b C) =
        exteriorDelta e v.val := by
      calc
        _ = exteriorDelta e v.val +
            (exteriorDelta e (componentRoot col b C) +
              exteriorDelta e (componentRoot col b C)) :=
          add_assoc _ _ _
        _ = _ := by rw [hzero, add_zero]
    rw [hsum] at hadd
    exact hadd
  have htop : S = ⊤ := by
    apply le_antisymm
    · exact le_top
    · intro f hf
      have hexpand : (∑ v : Exterior e, f v • exteriorDelta e v.val) = f := by
        funext w
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single w]
        · simp [exteriorDelta, deltaV]
        · intro v hv hne
          simp only [exteriorDelta, deltaV]
          by_cases heq : (w : Vertex t) = v.val
          · have hvw : v = w := Subtype.ext heq.symm
            exact (hne hvw).elim
          · simp [heq]
        · simp
      rw [← hexpand]
      apply Submodule.sum_mem
      intro v hv
      exact S.smul_mem (f v) (hdelta v)
  have hR : Module.finrank F2 R ≤ cc col b := by
    classical
    letI : Fintype (colorGraph col b).ConnectedComponent := Fintype.ofFinite _
    have hle := finrank_range_le_card (R := F2)
      (fun C : (colorGraph col b).ConnectedComponent =>
        exteriorDelta e (componentRoot col b C))
    change Module.finrank F2 R ≤ Nat.card
      (colorGraph col b).ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    exact hle
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (side e col b) R
  change Module.finrank F2 S + _ = _ at hdim
  rw [htop, finrank_top] at hdim
  omega

end HypercubeCanonicalCoefficientsROABPObstruction.Cut

-- Source module: CubeComplete
namespace HypercubeCanonicalCoefficientsROABPObstruction

/-- The original all-dimensions, all-certificates, all-variable-orders statement. -/
theorem checked_hypercube_obstruction : CandidateTheorem := by
  apply Cut.assemble
  · intro t _ D hD S hS u hu hUD v hvD
    exact Cut.cube_deletion_closed_set D hD S hS hu hUD hvD
  · exact fun e col b => Cut.finrank_exterior_le_side_add_cc e col b

end HypercubeCanonicalCoefficientsROABPObstruction

theorem solution : HypercubeCanonicalCoefficientsROABPObstruction.CandidateTheorem := HypercubeCanonicalCoefficientsROABPObstruction.checked_hypercube_obstruction

#print axioms solution
