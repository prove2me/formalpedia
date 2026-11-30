-- Prove2me | solution 1 for APSCounting893.Main.finite_initial_homotopy_resultant_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:44:35.110435+00:00
-- url     : https://prove2.me/submissions/d360aeea-7436-4fee-ba87-8820a4b3f112

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Trunc
import Theorems.hex_3b.hex_21.Thm_APSCounting893_Main_actual_initial_homotopy_series_identity
import Theorems.hex_6d.hex_15.Thm_APSCounting893_Main_homotopy_resultant_parameter_degree
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def initialHomogeneousPolynomial (n : ℕ) (A : Finset ℚ) :
    MvPolynomial (Fin (n+1)) ℚ :=
  ∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j

lemma initialHomogeneousPolynomial_homogeneous (n : ℕ) (A : Finset ℚ) :
    (initialHomogeneousPolynomial n A).IsHomogeneous A.card := by
  classical
  change (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j).IsHomogeneous _
  have h:=MvPolynomial.IsHomogeneous.prod A
    (fun k=>∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)
    (fun _=>1) (fun k hk=>MvPolynomial.IsHomogeneous.sum Finset.univ _ _
      (fun j hj=>(MvPolynomial.isHomogeneous_X ℚ j).C_mul (k^j.val)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using h

lemma initialHomogeneousPolynomial_affine (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (initialHomogeneousPolynomial n A)=initialAffineSystemEquation A := by
  classical
  simp only [initialHomogeneousPolynomial,initialAffineSystemEquation,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Algebra.algebraMap_self,MvPolynomial.algebraMap_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,mul_one]
  exact add_comm _ _

lemma initialHomogeneousPolynomial_restrict (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (initialHomogeneousPolynomial (n+1) A)=initialHomogeneousPolynomial n A := by
  classical
  simp only [initialHomogeneousPolynomial,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.killCompl_C]
  rw [Fin.sum_univ_castSucc]
  have hLast : MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (MvPolynomial.X (Fin.last (n+1)) : MvPolynomial (Fin (n+1+1)) ℚ)=0 := by
    have hn : Fin.last (n+1)∉Set.range (Fin.castSucc : Fin (n+1) → Fin (n+1+1)) := by
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j hj
    simp only [MvPolynomial.killCompl,MvPolynomial.aeval_X,dif_neg hn]
  rw [hLast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=MvPolynomial.killCompl_rename_app (Fin.castSucc_injective (n+1))
    (MvPolynomial.X j : MvPolynomial (Fin (n+1)) ℚ)
  rw [MvPolynomial.rename_X] at hh
  rw [hh]
  rfl
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma powerSeries_trunc_mul_congr {R : Type} [CommRing R] (N : ℕ)
    (f f' g g' : PowerSeries R)
    (hf : PowerSeries.trunc N f=PowerSeries.trunc N f')
    (hg : PowerSeries.trunc N g=PowerSeries.trunc N g') :
    PowerSeries.trunc N (f*g)=PowerSeries.trunc N (f'*g') := by
  rw [←PowerSeries.trunc_trunc_mul_trunc f g,
    ←PowerSeries.trunc_trunc_mul_trunc f' g',hf,hg]

lemma powerSeries_trunc_polynomial_evaluation {R σ : Type} [CommRing R]
    (N : ℕ) (rho : σ → PowerSeries R) (p : MvPolynomial σ (Polynomial R)) :
    PowerSeries.trunc N (MvPolynomial.aeval rho p)=
      PowerSeries.trunc N
        (MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho j)) p : PowerSeries R) := by
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id]
  | add p q hp hq=>
    simpa only [map_add,Polynomial.coe_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,Polynomial.coe_mul]
    exact powerSeries_trunc_mul_congr N _ _ _ _ hp (PowerSeries.trunc_trunc (rho j)).symm

lemma powerSeries_trunc_prod_congr {R ι : Type} [CommRing R] (N : ℕ)
    (s : Finset ι) (f g : ι → PowerSeries R)
    (h : ∀ i∈s,PowerSeries.trunc N (f i)=PowerSeries.trunc N (g i)) :
    PowerSeries.trunc N (∏ i∈s,f i)=PowerSeries.trunc N (∏ i∈s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>rfl
  | @insert i s hi ih=>
    simp only [Finset.prod_insert hi]
    exact powerSeries_trunc_mul_congr N _ _ _ _
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma powerSeries_trunc_pow_congr {R : Type} [CommRing R] (N : ℕ)
    (f g : PowerSeries R) (h : PowerSeries.trunc N f=PowerSeries.trunc N g) (e : ℕ) :
    PowerSeries.trunc N (f^e)=PowerSeries.trunc N (g^e) := by
  induction e with
  | zero=>rfl
  | succ e he=>
    simp only [pow_succ]
    exact powerSeries_trunc_mul_congr N _ _ _ _ he h

lemma homotopy_product_truncation_proof {R ι σ : Type} [CommRing R]
    (N : ℕ) (s : Finset ι) (e : ι → ℕ) (a : Polynomial R)
    (H : ι → MvPolynomial σ (Polynomial R)) (rho : ι → σ → PowerSeries R) :
    PowerSeries.trunc N
      ((a : PowerSeries R)*(∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i)))=
    PowerSeries.trunc N
      (a*(∏ i∈s,(MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) :
        Polynomial R) := by
  classical
  have hProd : PowerSeries.trunc N (∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i))=
      PowerSeries.trunc N
        (∏ i∈s,((MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i) :
          Polynomial R) : PowerSeries R)^(e i)) := by
    apply powerSeries_trunc_prod_congr
    intro i hi
    exact powerSeries_trunc_pow_congr N _ _
      (powerSeries_trunc_polynomial_evaluation N (rho i) (H i)) (e i)
  have hCoerce : ((a*(∏ i∈s,(MvPolynomial.eval
      (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) : Polynomial R) : PowerSeries R)=
      (a : PowerSeries R)*(∏ i∈s,((MvPolynomial.eval
        (fun j=>PowerSeries.trunc N (rho i j)) (H i) : Polynomial R) : PowerSeries R)^(e i)) := by
    change Polynomial.coeToPowerSeries.ringHom
      (a*(∏ i∈s,(MvPolynomial.eval
        (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)))=_
    rw [map_mul,map_prod]
    simp only [map_pow,Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hCoerce]
  exact powerSeries_trunc_mul_congr N _ _ _ _ rfl hProd
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma trunc_normalized_series_point {R : Type} [CommRing R] {n : ℕ}
    (M : ℕ) (rho : Fin n → PowerSeries R) :
    (fun j=>PowerSeries.trunc (M+1) (Fin.lastCases 1 rho j))=
      Fin.lastCases 1 (fun j=>PowerSeries.trunc (M+1) (rho j)) := by
  funext j
  refine Fin.lastCases ?_ (fun i=>?_) j <;> simp

lemma varying_series_product_truncation {R : Type} [CommRing R] (M N : ℕ)
    (e : ℕ → ℕ) (a : Polynomial R)
    (H : (j : ℕ) → MvPolynomial (Fin (j+1)) (Polynomial R))
    (S : (j : ℕ) → Finset (Fin j → PowerSeries R)) :
    PowerSeries.trunc (M+1)
      ((a : PowerSeries R)*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho) (H (j+1)))^(e j))=
    PowerSeries.trunc (M+1)
      ((a*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H (j+1)))^(e j) :
            Polynomial R) : PowerSeries R) := by
  classical
  have hInner (j : ℕ) :
      PowerSeries.trunc (M+1)
        (∏ rho∈S j,MvPolynomial.aeval (Fin.lastCases 1 rho) (H j))=
      PowerSeries.trunc (M+1)
        ((∏ rho∈S j,MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H j) :
            Polynomial R) : PowerSeries R) := by
    have hCoerce : ((∏ rho∈S j,MvPolynomial.eval
        (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H j) :
          Polynomial R) : PowerSeries R)=
        ∏ rho∈S j,((MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H j) :
            Polynomial R) : PowerSeries R) := by
      change Polynomial.coeToPowerSeries.ringHom
        (∏ rho∈S j,MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H j))=_
      rw [map_prod]
      rfl
    rw [hCoerce]
    apply powerSeries_trunc_prod_congr
    intro rho hr
    have h:=powerSeries_trunc_polynomial_evaluation (M+1) (Fin.lastCases 1 rho) (H j)
    rw [trunc_normalized_series_point] at h
    exact h
  have hCoerce : ((a*∏ j∈Finset.range N,
      (∏ rho∈S (j+1),MvPolynomial.eval
        (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H (j+1)))^(e j) :
          Polynomial R) : PowerSeries R)=
      (a : PowerSeries R)*∏ j∈Finset.range N,
        (((∏ rho∈S (j+1),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H (j+1)) :
            Polynomial R) : PowerSeries R))^(e j) := by
    change Polynomial.coeToPowerSeries.ringHom
      (a*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H (j+1)))^(e j))=_
    rw [map_mul,map_prod]
    simp only [map_pow,Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hCoerce]
  apply powerSeries_trunc_mul_congr _ _ _ _ _ rfl
  apply powerSeries_trunc_prod_congr
  intro j hj
  exact powerSeries_trunc_pow_congr _ _ _ (hInner (j+1)) (e j)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma recover_polynomial_from_varying_series_product {R : Type} [CommRing R]
    (M N : ℕ) (e : ℕ → ℕ) (a p : Polynomial R)
    (H : (j : ℕ) → MvPolynomial (Fin (j+1)) (Polynomial R))
    (S : (j : ℕ) → Finset (Fin j → PowerSeries R))
    (hp : p.natDegree ≤ M)
    (hProduct : (p : PowerSeries R)=
      (a : PowerSeries R)*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho) (H (j+1)))^(e j)) :
    p=PowerSeries.trunc (M+1)
      ((a*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i))) (H (j+1)))^(e j) :
            Polynomial R) : PowerSeries R) := by
  have h:=congrArg (PowerSeries.trunc (M+1)) hProduct
  rw [PowerSeries.trunc_coe_eq_self (by omega)] at h
  exact h.trans (varying_series_product_truncation M N e a H S)
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneousResultant_map_light {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i=>MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hCast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hCast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_5

section Component_6

set_option autoImplicit false
namespace APSCounting893.Main
lemma homotopy_polynomial_specialization_one {R σ : Type} [CommRing R]
    (G F : MvPolynomial σ R) :
    MvPolynomial.map (Polynomial.evalRingHom (1 : R))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F)=F := by
  have hComp : (Polynomial.evalRingHom (1 : R)).comp Polynomial.C=RingHom.id R := by
    ext a
    simp
  simp [MvPolynomial.map_map,hComp,MvPolynomial.map_id]

lemma homotopy_resultant_endpoint {R : Type} [CommRing R] {n : ℕ}
    (d : Fin n → ℕ) (G F : Fin n → MvPolynomial (Fin n) R) :
    Polynomial.eval 1
      (homogeneousResultant d (fun i=>
        (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)))=
      homogeneousResultant d F := by
  change (Polynomial.evalRingHom (1 : R)) _=_
  rw [homogeneousResultant_map_light]
  simp only [homotopy_polynomial_specialization_one]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_initial_homotopy_resultant_recovery_proof
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ j∈Finset.univ.erase i,(A j.val).card
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ rho∈S (j+1),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  classical
  let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
    (1-MvPolynomial.C Polynomial.X)*
      MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
  let M : ℕ:=∑ i : Fin (N+1),∏ j∈Finset.univ.erase i,(A j.val).card
  let d : Fin (N+1) → ℕ:=fun i=>(A i.val).card
  let e : ℕ → ℕ:=fun j=>∏ k∈Finset.Ico (j+2) (N+1),(A k).card
  let a : Polynomial ℚ:=(MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
    (∏ k∈Finset.range N,(A (k+1)).card)
  let R : Polynomial ℚ:=homogeneousResultant d (H N)
  obtain ⟨S,hCard,hRoots,hConst,hProduct⟩:=
    actual_initial_homotopy_series_identity A N F hA hDegree hF hRestrict
  refine ⟨S,hCard,hRoots,hConst,?_⟩
  have hd : ∀ i,0 < d i:=fun i=>hDegree i.val (by have hi:=i.isLt;omega)
  have hDeg : R.natDegree ≤ M :=
    homotopy_resultant_parameter_degree d hd
      (fun i=>initialHomogeneousPolynomial N (A i.val)) (F N)
  have hSeries : (R : PowerSeries ℚ)=
      (a : PowerSeries ℚ)*∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
          (H (j+1) (Fin.last (j+1))))^(e j) := by
    simpa only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,
      Polynomial.coe_pow,id_eq,a,e,R,H,d,initialHomogeneousPolynomial] using hProduct
  have hRecover:=recover_polynomial_from_varying_series_product M N e a R
    (fun j=>H j (Fin.last j)) S hDeg hSeries
  have hEndpoint : Polynomial.eval 1 R=homogeneousResultant d (F N) :=
    homotopy_resultant_endpoint d (fun i=>initialHomogeneousPolynomial N (A i.val)) (F N)
  exact hEndpoint.symm.trans (congrArg (Polynomial.eval 1) hRecover)
end APSCounting893.Main
end Component_7

open APSCounting893.Main
theorem solution
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ j∈Finset.univ.erase i,(A j.val).card
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ rho∈S (j+1),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  exact finite_initial_homotopy_resultant_recovery_proof A N F hA hDegree hF hRestrict
