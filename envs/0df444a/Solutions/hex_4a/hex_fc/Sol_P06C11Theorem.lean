-- Prove2me | solution 1 for P06C11Theorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:05:38.513137+00:00
-- url     : https://prove2.me/submissions/9425e4e5-8418-4457-b520-9a3b256ba41b

import Definitions.hex_39.hex_0f.Def_P06C11Result
namespace DifferenceDegree
open MvPolynomial
variable {n : Nat}
noncomputable section
private theorem monobound {A B : Type} (a : A→P B) {D : Nat} (ha:∀i,(a i).totalDegree≤D) (e : A→₀Nat) (c : K) :
  (aeval a (monomial e c)).totalDegree≤D*e.sum (fun _ t=>t) := by
  rw [aeval_monomial];apply (totalDegree_mul _ _).trans;simp only [algebraMap_eq,totalDegree_C,zero_add]
  refine (totalDegree_finsetProd e.support (fun i=>a i ^ e i)).trans ?_
  rw [Finsupp.sum,Finset.mul_sum];apply Finset.sum_le_sum;intro i _;rw [Nat.mul_comm D (e i)];exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (ha i))
private theorem bound {A B : Type} (a : A→P B) {D : Nat} (ha:∀i,(a i).totalDegree≤D) (p : P A) :
    (aeval a p).totalDegree≤D*p.totalDegree:=by
  classical
  conv_lhs=>rw [p.as_sum];rw [map_sum]
  apply totalDegree_finsetSum_le;intro e he;exact (monobound a ha e _).trans (Nat.mul_le_mul_left _ (le_totalDegree he))
private theorem composition {A B C : Type} (a : A→P B) (b : B→P C) (p : P A) : aeval b (aeval a p)=aeval (fun i=>aeval b (a i)) p:=by
  have eq : (aeval b).comp (aeval a)=aeval (fun i=>aeval b (a i)):=by ext i;simp
  exact DFunLike.congr_fun eq p
private theorem aa {A : Type} (p : P A) : p+p=0 := CharTwo.add_self_eq_zero _
private theorem cancel {A : Type} (x y z : P A) : (x+y)+(y+z)=x+z := by rw [add_assoc,←add_assoc y y z,aa,zero_add]
private theorem transfer (z : Xs n→P (Xs n)) (p : P (Xs n)) : aeval (images z) (aeval emb p)=p := by
  rw [composition];simp [emb,images,aeval_X_left]
private theorem linSpec (z : Xs n→P (Xs n)) (Q : Xs n→P (Xs n)) : aeval (images z) (linear Q)=∑i,z i*Q i := by
  simp only [linear,map_sum,map_mul,transfer];simp [hole,images]
private theorem degdef (p : P (Xs n)) (h:0<p.totalDegree) : (p^2+p).totalDegree=2*p.totalDegree := by
  have nz:p≠0:=by rintro rfl;simp at h
  have u:(p^2).totalDegree=2*p.totalDegree:=by rw [pow_two,totalDegree_mul_of_isDomain nz nz];omega
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [u];omega),u]
private theorem bindeg (i : Xs n) : (Bin i).totalDegree=2 := by apply (degdef (X i) (by simp)).trans;simp
private theorem square (p : P (Xs n)) : aeval (fun i=>X i^2) p=p^2:=by
  induction p using MvPolynomial.induction_on with
  | C c=>have all : ∀a : ZMod 2,a^2=a:=by decide
         rw [aeval_C];change MvPolynomial.C c=(MvPolynomial.C c : P (Xs n))^2
         rw [←map_pow,all c]
  | add p q hp hq=>rw [map_add,hp,hq];simp [add_pow_two,CharTwo.two_eq_zero]
  | mul_X p i hp=>simp [hp,mul_pow]
private theorem allLower (p : P (Xs n)) (hp:0<p.totalDegree) (H : P (J n)) (hc:isCert p H) : p.totalDegree≤H.totalDegree:=by
  have h:=bound (images Bin) (D:=2) (fun a=>by cases a <;>simp [images,bindeg]) H
  rw [hc.2,degdef _ hp] at h;omega
private def sh (i : Xs n) : P (J n):=emb i+hole i
private theorem shift (p : P (Xs n)) : isCert p (aeval sh p+aeval emb p) := by
  have zero : (fun i:Xs n=>aeval (images fun _=>0) (sh i))=X:=by funext i;simp [images,sh,emb,hole]
  have b : (fun i:Xs n=>aeval (images Bin) (sh i))=(fun i=>X i^2):=by
    funext i;simp only [images,sh,emb,hole,map_add,aeval_X,Sum.elim_inl,Sum.elim_inr,Bin];rw [add_comm _ (X _^2+_),add_assoc,aa,add_zero]
  constructor
  · rw [map_add,transfer,composition,zero,aeval_X_left];exact aa p
  · rw [map_add,transfer,composition,b,square]
private theorem shiftdeg (p : P (Xs n)) : (aeval sh p+aeval emb p).totalDegree≤p.totalDegree:=by
  apply (totalDegree_add ..).trans;apply max_le
  · simpa using bound sh (D:=1) (fun i=>by apply (totalDegree_add ..).trans;simp [emb,hole]) p
  · simpa using bound emb (D:=1) (fun i=>by simp [emb]) p
private def sig (k : Nat) (i : Xs n) : P (Xs n):=if i.val<k then X i^2 else X i
private theorem sigBound (k) (p : P (Xs n)) : (aeval (sig k) p).totalDegree≤2*p.totalDegree:=by
  apply bound;intro i;simp only [sig];split <;>simp
private theorem specDiff (i : Xs n) (p : P (Xs n)) : ∃q,Bin i*q=aeval (sig (i.val+1)) p+aeval (sig i.val) p := by
  let A:P (Xs n)→ₐ[K]P (Xs n):=aeval (sig (i.val+1));let B:P (Xs n)→ₐ[K]P (Xs n):=aeval (sig i.val)
  change ∃ q,Bin i*q=A p+B p
  induction p using MvPolynomial.induction_on with
  | C c=>exact ⟨0,by simp [A,B,aa]⟩
  | add p q ip iq=>obtain ⟨a,ha⟩:=ip;obtain ⟨b,hb⟩:=iq;exact ⟨a+b,by rw [mul_add,ha,hb,map_add,map_add];ring⟩
  | mul_X p j ih=>
    obtain ⟨q,hq⟩:=ih
    have diff:Bin i*(if j=i then 1 else 0)=A (X j)+B (X j):=by
      by_cases e:j=i
      · subst j;simp [A,B,sig,Bin]
      · have hn : j.val ≠ i.val := fun h=>e (Fin.ext h)
        have equiv : (j.val < i.val+1) ↔ j.val < i.val := by omega
        simp only [A,B,aeval_X,sig,if_neg e,mul_zero,equiv,aa]
    refine ⟨q*A (X j)+B p*(if j=i then 1 else 0),?_⟩
    calc Bin i*_= (Bin i*q)*A (X j)+B p*(Bin i*(if j=i then 1 else 0)):=by ring
         _=A (p*X j)+B (p*X j):=by rw [hq,diff,map_mul,map_mul];ring_nf <;>simp [CharTwo.two_eq_zero]
private theorem telescope (p : P (Xs n)) (Q : Xs n→P (Xs n)) (h:∀i,Bin i*Q i=aeval (sig (i.val+1)) p+aeval (sig i.val) p) : (∑i,Bin i*Q i)=p^2+p := by
  have tel (k) : (∑j∈Finset.range k, (aeval (sig (j+1)) p+aeval (sig j) p))=aeval (sig k) p+aeval (sig 0) p:=by
    induction k with
    | zero=>simp [aa]
    | succ k ih=>rw [Finset.sum_range_succ,ih,add_comm (aeval (sig k) p+_),cancel]
  have u:(sig 0 : Xs n→P (Xs n))=X:=by funext i;simp [sig]
  have v:(sig n : Xs n→P (Xs n))=(fun i=>X i^2):=by funext i;simp [sig,i.isLt]
  simp_rw [h];rw [←Finset.sum_range (f:=fun j=>aeval (sig (j+1)) p+aeval (sig j) p),tel,v,u,square,aeval_X_left];rfl
private theorem embedDegree (p : P (Xs n)) : (aeval emb p).totalDegree=p.totalDegree:=by
  apply le_antisymm
  · simpa using bound emb (D:=1) (fun i=>by simp [emb]) p
  · have w:=bound (images fun _=>0) (D:=1) (fun i=>by cases i <;>simp [images]) (aeval emb p);simpa only [transfer,one_mul] using w
private theorem coeffBound (Q : Xs n→P (Xs n)) (i : Xs n) (nz:Q i≠0) : 1+(Q i).totalDegree≤(linear Q).totalDegree:=by
  classical
  let sel:J n→P (J n):=Sum.elim emb (fun j=>if j=i then hole j else 0)
  have hfix (p : P (Xs n)):aeval sel (aeval emb p)=aeval emb p:=by rw [composition];simp [emb,sel];rfl
  have cut:aeval sel (linear Q)=hole i*aeval emb (Q i):=by
    simp only [linear,map_sum,map_mul,hfix,hole,aeval_X];change (∑j,(if j=i then hole j else 0)*aeval emb (Q j))=_;simp [ite_mul,hole]
  have nn:aeval emb (Q i)≠0:=fun eq=>nz (by rw [←transfer (fun _=>0) (Q i),eq,map_zero])
  have h:=bound sel (D:=1) (fun j=>by
    rcases j with j|j
    · simp [sel,emb]
    · by_cases e:j=i <;>simp [sel,hole,e]) (linear Q)
  have h0 : hole i≠0 := X_ne_zero _
  rw [cut,totalDegree_mul_of_isDomain h0 nn,embedDegree] at h;simpa [hole] using h
private theorem linLower (p : P (Xs n)) (hp:0<p.totalDegree) (Q : Xs n→P (Xs n)) (hc:isCert p (linear Q)) : 2*p.totalDegree-1≤(linear Q).totalDegree:=by
  have eq:=hc.2;rw [linSpec] at eq
  have z:(∑i,Bin i*Q i).totalDegree≤(linear Q).totalDegree+1:=by
    apply totalDegree_finsetSum_le;intro i _;by_cases e:Q i=0
    · simp [e]
    · have h:=coeffBound Q i e;have v:=totalDegree_mul (Bin i) (Q i);rw [bindeg] at v;omega
  rw [eq,degdef _ hp] at z;omega
private theorem linWitness (p : P (Xs n)) (hp:0<p.totalDegree) : ∃ Q : Xs n→P (Xs n),isCert p (linear Q) ∧ (linear Q).totalDegree≤2*p.totalDegree-1:=by
  classical
  choose Q h using (fun i:Xs n=>specDiff i p)
  refine ⟨Q,⟨by simp [linSpec],by rw [linSpec,telescope p Q h]⟩,?_⟩
  apply totalDegree_finsetSum_le;intro i _;by_cases eq:Q i=0
  · simp [eq]
  · have bn:Bin i≠0:=by intro w;have e:=bindeg i;simp [w] at e
    have hh:=(totalDegree_add ..).trans (max_le (sigBound (i.val+1) p) (sigBound i.val p))
    rw [←h i,totalDegree_mul_of_isDomain bn eq,bindeg] at hh
    have q:=totalDegree_mul (hole i) (aeval emb (Q i));rw [embedDegree] at q;change (hole i).totalDegree+(Q i).totalDegree≥_ at q
    simp only [hole,totalDegree_X] at q ⊢;omega
/-- Ordinary joint total degree; no conditions on intermediate gate degrees. -/
theorem exact_semantic (p : P (Xs n)) (hp:0<p.totalDegree) :
    ((∃H,isCert p H ∧ H.totalDegree=p.totalDegree) ∧ ∀H,isCert p H→p.totalDegree≤H.totalDegree) ∧
    ((∃Q,isCert p (linear Q) ∧ (linear Q).totalDegree=2*p.totalDegree-1) ∧ ∀Q,isCert p (linear Q)→2*p.totalDegree-1≤(linear Q).totalDegree):=by
  obtain ⟨Q,h,q⟩:=linWitness p hp
  exact ⟨⟨⟨_,shift p,le_antisymm (shiftdeg p) (allLower p hp _ (shift p))⟩,allLower p hp⟩,⟨⟨Q,h,le_antisymm q (linLower p hp Q h)⟩,linLower p hp⟩⟩
end
end DifferenceDegree

theorem solution {n : ℕ} (p : DifferenceDegree.P (DifferenceDegree.Xs n)) (hp : 0 < p.totalDegree) :
    ((∃ H, DifferenceDegree.isCert p H ∧ H.totalDegree = p.totalDegree) ∧
      ∀ H, DifferenceDegree.isCert p H → p.totalDegree ≤ H.totalDegree) ∧
    ((∃ Q, DifferenceDegree.isCert p (DifferenceDegree.linear Q) ∧
      (DifferenceDegree.linear Q).totalDegree = 2*p.totalDegree - 1) ∧
      ∀ Q, DifferenceDegree.isCert p (DifferenceDegree.linear Q) →
        2*p.totalDegree - 1 ≤ (DifferenceDegree.linear Q).totalDegree) := by
  exact DifferenceDegree.exact_semantic p hp
