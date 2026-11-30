-- Prove2me | solution 1 for APSCounting893.Main.initial_tuple_resultant_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:59:07.333572+00:00
-- url     : https://prove2.me/submissions/eea3ae79-b10c-4b41-b749-de4e0259298a

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.PowerSeries.Basic
import Theorems.hex_ae.hex_c1.Thm_APSCounting893_Main_finite_initial_homotopy_resultant_recovery
import Theorems.hex_0e.hex_22.Thm_APSCounting893_Main_initial_homogeneous_polynomial_identities
import Theorems.hex_a4.hex_9b.Thm_APSCounting893_Main_initial_tuple_homotopy_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_dehomogenize_last {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval₂ f (Fin.lastCases 1 x) p=
      MvPolynomial.eval₂ f x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp
    · simp
lemma eval_dehomogenize_last_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval (Fin.lastCases 1 x) (MvPolynomial.map (algebraMap R S) p)=
      MvPolynomial.aeval x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  rw [MvPolynomial.eval_map]
  exact eval_dehomogenize_last _ p x
lemma finite_series_homogeneous_roots {R K : Type} [CommRing R] [CommRing K]
    (f : PowerSeries R →+* K) (hf : Function.Injective f) {n : ℕ}
    (S : Finset (Fin n → PowerSeries R))
    (H : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (hRoots : ∀ rho∈S,∀ i,MvPolynomial.aeval rho
      (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)))) (H i))=0) :
    ∃ P : Finset (Fin (n+1) → K),P.card=S.card ∧
      ∀ p∈P,p (Fin.last n)=1 ∧ ∀ i,
        MvPolynomial.eval p
          (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H i))=0 := by
  classical
  let lift : (Fin n → PowerSeries R) → Fin (n+1) → K:=
    fun rho=>Fin.lastCases 1 (fun j=>f (rho j))
  have hLift : Function.Injective lift := by
    intro rho sigma he
    funext j
    apply hf
    have h:=congrFun he j.castSucc
    simpa only [lift,Fin.lastCases_castSucc] using h
  refine ⟨S.image lift,Finset.card_image_of_injective S hLift,?_⟩
  intro p hp
  obtain ⟨rho,hr,rfl⟩:=Finset.mem_image.mp hp
  refine ⟨by simp only [lift,Fin.lastCases_last],?_⟩
  intro i
  have h:=congrArg f (hRoots rho hr i)
  rw [map_zero] at h
  have hEv : MvPolynomial.eval (lift rho)
      (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H i))=
      f (MvPolynomial.eval (Fin.lastCases 1 rho)
        (MvPolynomial.map (algebraMap (Polynomial R) (PowerSeries R)) (H i))) := by
    rw [MvPolynomial.eval_map,MvPolynomial.eval_map,MvPolynomial.eval₂_comp_left]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp [lift]
  rw [hEv,eval_dehomogenize_last_map]
  exact h
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneous_series_evaluation_map {R K : Type} [CommRing R] [CommRing K]
    (f : PowerSeries R →+* K) {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.eval (Fin.lastCases 1 (fun j=>f (rho j)))
      (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) H)=
      f (MvPolynomial.aeval (Fin.lastCases 1 rho) H) := by
  rw [MvPolynomial.eval_map,MvPolynomial.aeval_def,MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k=>?_) j <;> simp

lemma homogeneous_series_evaluation_dehomogenize {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.aeval (Fin.lastCases 1 rho) H=
      MvPolynomial.aeval rho
        (MvPolynomial.aeval (Fin.lastCases 1
          (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)))) H) :=
  eval_dehomogenize_last _ H rho
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma dehomogenize_last_coefficient_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) S)))
      (MvPolynomial.map f p)=
    MvPolynomial.map f
      (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
lemma initial_tuple_resultant_recovery_proof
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
    ∃ lift : (j : ℕ) → ((i : Fin j) → A i.val) → Fin j → PowerSeries ℚ,
      (∀ j c,(∀ i,PowerSeries.constantCoeff (lift j c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j c)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) c i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  classical
  dsimp only
  let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
    (1-MvPolynomial.C Polynomial.X)*
      MvPolynomial.map Polynomial.C (∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
  let M : ℕ:=∑ i : Fin (N+1),∏ j∈Finset.univ.erase i,(A j.val).card
  let dhR (j : ℕ) : MvPolynomial (Fin (j+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin j) ℚ:=
    MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin j=>(MvPolynomial.X i : MvPolynomial (Fin j) ℚ)))
  let dhP (j : ℕ) : MvPolynomial (Fin (j+1)) (Polynomial ℚ) →ₐ[Polynomial ℚ]
      MvPolynomial (Fin j) (Polynomial ℚ):=
    MvPolynomial.aeval (Fin.lastCases 1
      (fun i : Fin j=>(MvPolynomial.X i : MvPolynomial (Fin j) (Polynomial ℚ))))
  have hDH (j : ℕ) (i : Fin j) : dhP j (H j i.castSucc)=
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (dhR j (F j i.castSucc)) := by
    have hAffine:=(initial_homogeneous_polynomial_identities j (A i.val)).2.1
    simp only [H,dhP,map_add,map_mul,map_sub,map_one,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,dehomogenize_last_coefficient_map,Fin.val_castSucc,hAffine]
    rfl
  have hEval (j : ℕ) (rho : Fin j → PowerSeries ℚ) (i : Fin j) :
      MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=
        MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i.val))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (dhR j (F j i.castSucc))) := by
    rw [homogeneous_series_evaluation_dehomogenize]
    change MvPolynomial.aeval rho (dhP j (H j i.castSucc))=_
    rw [hDH]
  have hTuple (j : ℕ):=initial_tuple_homotopy_product
    (fun i : Fin j=>A i.val)
    (fun i k hik=>hA i.val k.val (fun he=>hik (Fin.ext he)))
    (fun i : Fin j=>dhR j (F j i.castSucc))
  choose lift hLift hInject hReindex using hTuple
  obtain ⟨S,hCard,hSRoots,hSConst,hRes⟩:=
    finite_initial_homotopy_resultant_recovery A N F hA hDegree hF hRestrict
  refine ⟨lift,?_,hInject,?_⟩
  · intro j c
    refine ⟨(hLift j c).1,?_⟩
    intro i
    rw [hEval]
    exact (hLift j c).2 i
  · have hSProperty (j : ℕ) : ∀ rho∈S j,
        (∀ i : Fin j,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i.val))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (dhR j (F j i.castSucc)))=0) ∧
        ∃ r : Fin j → ℚ,(∀ i,r i∈A i.val) ∧
          ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i := by
      intro rho hrho
      refine ⟨?_,hSConst j rho hrho⟩
      intro i
      rw [←hEval]
      exact hSRoots j rho hrho i
    have hFactors (j : ℕ) :
        (∏ rho∈S (j+1),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
          (H (j+1) (Fin.last (j+1))))=
        ∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) c i)))
          (H (j+1) (Fin.last (j+1))) :=
      hReindex (j+1) (S (j+1)) (hCard (j+1)) (hSProperty (j+1)) _
    have hProducts :
        (∏ j∈Finset.range N,
          (∏ rho∈S (j+1),MvPolynomial.eval
            (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
            (H (j+1) (Fin.last (j+1))))^
              (∏ k∈Finset.Ico (j+2) (N+1),(A k).card))=
        ∏ j∈Finset.range N,
          (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
            (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) c i)))
            (H (j+1) (Fin.last (j+1))))^
              (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hFactors]
    change homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
      Polynomial.eval 1 (PowerSeries.trunc (M+1)
        (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
            (∏ k∈Finset.range N,(A (k+1)).card)*
          ∏ j∈Finset.range N,
            (∏ rho∈S (j+1),MvPolynomial.eval
              (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
              (H (j+1) (Fin.last (j+1))))^
                (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                  Polynomial ℚ) : PowerSeries ℚ)) at hRes
    rw [hProducts] at hRes
    exact hRes
end APSCounting893.Main
end Component_3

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
    ∃ lift : (j : ℕ) → ((i : Fin j) → A i.val) → Fin j → PowerSeries ℚ,
      (∀ j c,(∀ i,PowerSeries.constantCoeff (lift j c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j c)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) c i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  exact initial_tuple_resultant_recovery_proof A N F hA hDegree hF hRestrict
