-- Prove2me | solution 1 for APSCounting893.Main.deterministic_full_source_output_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:29:43.386125+00:00
-- url     : https://prove2.me/submissions/204b8969-410f-4d21-abab-8733d4856b24

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
import Theorems.hex_25.hex_47.Thm_APSCounting893_Main_universal_full_source_output_projection_certificate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
namespace APSCounting893.Main
lemma universal_full_source_output_projection_certificate_proof
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin ((m+1)+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (phi : K →+* L)
        (A : Fin (r+1) × Fin ((m+1)+1) → L),MvPolynomial.eval₂ phi A q≠0 →
        RSCapacity.algDim (imageClosure (fun i : Fin (r+1) =>
          ∑ t : Fin (m+1),MvPolynomial.C (A (i,t.succ))*MvPolynomial.map phi (F t)))=((r:ℕ∞):WithBot ℕ∞) ∧
        ((0 : Affine L (m+1))∈imageClosure (fun t => MvPolynomial.map phi (F t)) ↔
          (0 : Affine L (r+1))∈imageClosure (fun i =>
            ∑ t : Fin (m+1),MvPolynomial.C (A (i,t.succ))*MvPolynomial.map phi (F t))) := by
  exact universal_full_source_output_projection_certificate F hdim d hd hdeg
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

def kroneckerExponent {n : ℕ} (B : ℕ) (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n,e i*B^i.val
lemma kroneckerExponent_succ {n : ℕ} (B : ℕ) (e : Fin (n+1) → ℕ) :
    kroneckerExponent B e=e 0+B*kroneckerExponent B (fun i : Fin n=>e i.succ) := by
  unfold kroneckerExponent
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma kroneckerExponent_injective {n : ℕ} (B : ℕ) (hB : 0<B)
    (e f : Fin n → ℕ) (he : ∀ i,e i<B) (hf : ∀ i,f i<B)
    (h : kroneckerExponent B e=kroneckerExponent B f) : e=f := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have he0 : e 0=f 0 := by
      have hh := congrArg (fun z : ℕ=>z%B) h
      simpa only [kroneckerExponent_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0),Nat.mod_eq_of_lt (hf 0)] using hh
    have ht : kroneckerExponent B (fun i : Fin n=>e i.succ)=
        kroneckerExponent B (fun i : Fin n=>f i.succ) := by
      rw [kroneckerExponent_succ,kroneckerExponent_succ,he0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have hi := ih (fun i=>e i.succ) (fun i=>f i.succ) (fun i=>he i.succ) (fun i=>hf i.succ) ht
    funext i
    refine Fin.cases he0 (fun j=>congrFun hi j) i
lemma kroneckerExponent_lt {n : ℕ} (B : ℕ) (hB : 0<B) (e : Fin n → ℕ)
    (he : ∀ i,e i<B) : kroneckerExponent B e<B^n := by
  induction n with
  | zero => simp [kroneckerExponent]
  | succ n ih =>
    rw [kroneckerExponent_succ,pow_succ]
    have ht := ih (fun i=>e i.succ) (fun i=>he i.succ)
    have hz := he 0
    nlinarith
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial

lemma kroneckerPolynomial_monomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (e : Fin n →₀ ℕ) (a : R) :
    kroneckerPolynomial B (MvPolynomial.monomial e a)=
      Polynomial.monomial (kroneckerExponent B e) a := by
  classical
  unfold kroneckerPolynomial
  rw [MvPolynomial.eval₂Hom_monomial]
  have hp : e.prod (fun (i : Fin n) (k : ℕ)=>((Polynomial.X : Polynomial R)^(B^i.val))^k)=
      (Polynomial.X : Polynomial R)^(kroneckerExponent B e) := by
    rw [Finsupp.prod_fintype]
    · simp only [←pow_mul,Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold kroneckerExponent
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.mul_comm]
    · intro i
      simp
  rw [hp,Polynomial.C_mul_X_pow_eq_monomial]

lemma kroneckerPolynomial_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i<B) (he : ∀ i,e i<B) :
    (kroneckerPolynomial B p).coeff (kroneckerExponent B e)=p.coeff e := by
  classical
  have hExpand : kroneckerPolynomial B p=∑ f ∈ p.support,
      Polynomial.monomial (kroneckerExponent B f) (p.coeff f) := by
    unfold kroneckerPolynomial
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact kroneckerPolynomial_monomial B f (p.coeff f)
  rw [hExpand,Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial (kroneckerExponent B e) (p.coeff e)).coeff (kroneckerExponent B e) := by
      apply Finset.sum_eq_single e
      · intro f hf hfe
        rw [Polynomial.coeff_monomial]
        have hneq : kroneckerExponent B f≠kroneckerExponent B e := by
          intro hh
          apply hfe
          apply Finsupp.ext
          exact congrFun (kroneckerExponent_injective B hB f e (hSupport f hf) he hh)
        simp only [hneq,ite_false]
      · intro hnot
        simp only [Polynomial.coeff_monomial,ite_true]
        exact not_not.mp (fun hz => hnot (MvPolynomial.mem_support_iff.mpr hz))
    _ = p.coeff e := by simp
end APSCounting893.Main

end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma kronecker_polynomial_nonzero_of_degree_lt {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (hp : p≠0)
    (hDegree : p.totalDegree<B) : kroneckerPolynomial B p≠0 := by
  classical
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hp
  have hSupp : ∀ f∈p.support,∀ i,f i<B := by
    intro f hf i
    exact ((MvPolynomial.degreeOf_le_iff.mp (MvPolynomial.degreeOf_le_totalDegree p i)) f hf).trans_lt hDegree
  intro hz
  have h := kroneckerPolynomial_coeff B hB p e hSupp (hSupp e he)
  rw [hz,Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp he) h.symm
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma kronecker_point_nonvanishing {K L σ : Type} [CommRing K] [CommRing L]
    {n : ℕ} (e : σ ≃ Fin n) (tau : Polynomial K →+* L) (hTau : Function.Injective tau)
    (B : ℕ) (hB : 0<B) (p : MvPolynomial σ K) (hp : p≠0) (hDegree : p.totalDegree<B) :
    MvPolynomial.eval₂ (tau.comp Polynomial.C)
      (fun i => tau (Polynomial.X^(B^(e i).val))) p≠0 := by
  have hRename : MvPolynomial.rename e p≠0 := by
    simpa only [map_zero] using (MvPolynomial.rename_injective e e.injective).ne hp
  have hKron := kronecker_polynomial_nonzero_of_degree_lt B hB
    (MvPolynomial.rename e p) hRename ((MvPolynomial.totalDegree_rename_le e p).trans_lt hDegree)
  have h : tau (kroneckerPolynomial B (MvPolynomial.rename e p))=
      MvPolynomial.eval₂ (tau.comp Polynomial.C)
        (fun i => tau (Polynomial.X^(B^(e i).val))) p := by
    unfold kroneckerPolynomial
    rw [MvPolynomial.map_eval₂Hom]
    change MvPolynomial.eval₂ (tau.comp Polynomial.C)
      (fun i : Fin n => tau (Polynomial.X^(B^i.val))) (MvPolynomial.rename e p)=_
    rw [MvPolynomial.eval₂_rename]
    rfl
  rw [←h]
  exact fun hz => hKron (hTau (by simpa only [map_zero] using hz))
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def kroneckerOutputProjection {K : Type} [Field K] {r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin r) K) (B : ℕ) :
    Fin (r+1) → MvPolynomial (Fin r) (FractionRing (Polynomial K)) :=
  fun i => ∑ j : Fin (m+1),
    MvPolynomial.C ((algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)^
      (B^(finProdFinEquiv (i,j.succ)).val))*
      MvPolynomial.map (algebraMap K (FractionRing (Polynomial K))) (F j)
lemma deterministic_full_source_output_projection_proof
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (d B : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d)
    (hB : (r+1)*d^r<B) :
    let E := FractionRing (Polynomial K)
    let G := kroneckerOutputProjection F B
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j)))=
        ((r:ℕ∞):WithBot ℕ∞) ∧
      ((0 : Affine (AlgebraicClosure K) (m+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)) ↔
        (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j))) := by
  classical
  dsimp only
  let E := FractionRing (Polynomial K)
  let L := AlgebraicClosure E
  let tau : Polynomial K →+* L := (algebraMap E L).comp (algebraMap (Polynomial K) E)
  let phi : K →+* L := tau.comp Polynomial.C
  let A : Fin (r+1) × Fin ((m+1)+1) → L :=
    fun a => tau (Polynomial.X^(B^(finProdFinEquiv a).val))
  have hTau : Function.Injective tau :=
    (algebraMap E L).injective.comp (IsFractionRing.injective (Polynomial K) E)
  obtain ⟨q,hq,hqd,hGood⟩ := universal_full_source_output_projection_certificate_proof F hdim d hd hdeg
  have hA : MvPolynomial.eval₂ phi A q≠0 :=
    kronecker_point_nonvanishing finProdFinEquiv tau hTau B (by omega) q hq (hqd.trans_lt hB)
  have hResult := hGood L phi A hA
  have hPhi : phi=(algebraMap E L).comp (algebraMap K E) := by
    ext a
    change algebraMap E L (algebraMap (Polynomial K) E (Polynomial.C a))=
      algebraMap E L (algebraMap K E a)
    congr 1
  have hPoint (a : Fin (r+1) × Fin ((m+1)+1)) :
      A a=algebraMap E L ((algebraMap (Polynomial K) E Polynomial.X)^(B^(finProdFinEquiv a).val)) := by
    change tau (Polynomial.X^(B^(finProdFinEquiv a).val))=_
    rw [map_pow,map_pow]
    rfl
  have hCoeff (j : Fin (m+1)) : MvPolynomial.map phi (F j)=
      MvPolynomial.map (algebraMap E L) (MvPolynomial.map (algebraMap K E) (F j)) := by
    rw [MvPolynomial.map_map,←hPhi]
  have hMap : (fun i : Fin (r+1) => ∑ j : Fin (m+1),
        MvPolynomial.C (A (i,j.succ))*MvPolynomial.map phi (F j))=
      (fun i => MvPolynomial.map (algebraMap E L) (kroneckerOutputProjection F B i)) := by
    funext i
    simp only [kroneckerOutputProjection,map_sum,map_mul,MvPolynomial.map_C]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hPoint,hCoeff]
  rw [hMap] at hResult
  letI : Algebra K L := phi.toAlgebra
  have hOrigin : ((0 : Affine (AlgebraicClosure K) (m+1))∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) ↔
      ((0 : Affine L (m+1))∈imageClosure (fun j => MvPolynomial.map phi (F j))) :=
    (origin_relations_descent (E:=AlgebraicClosure K) F).trans
      (origin_relations_descent (E:=L) F).symm
  exact ⟨hResult.1,hOrigin.trans hResult.2⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (d B : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d)
    (hB : (r+1)*d^r<B) :
    let E := FractionRing (Polynomial K)
    let G : Fin (r+1) → MvPolynomial (Fin r) E := fun i => ∑ j : Fin (m+1),
      MvPolynomial.C ((algebraMap (Polynomial K) E Polynomial.X)^
        (B^(finProdFinEquiv (i,j.succ)).val))*MvPolynomial.map (algebraMap K E) (F j)
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j)))=
        ((r:ℕ∞):WithBot ℕ∞) ∧
      ((0 : Affine (AlgebraicClosure K) (m+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)) ↔
        (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j))) := by
  exact deterministic_full_source_output_projection_proof F hdim d B hd hdeg hB

