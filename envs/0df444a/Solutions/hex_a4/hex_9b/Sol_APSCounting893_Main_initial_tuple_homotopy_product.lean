-- Prove2me | solution 1 for APSCounting893.Main.initial_tuple_homotopy_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:52:44.257697+00:00
-- url     : https://prove2.me/submissions/47ca5d61-7907-4f30-9c8c-7311ca76adb2

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Theorems.hex_5c.hex_25.Thm_APSCounting893_Main_formal_root_at_constant_point
import Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
import Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_jacobian_base_change {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (H : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial.map f (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (MvPolynomial.map f (H i)))).det := by
  classical
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.pderiv_map.symm
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma homotopy_specialization_zero {R : Type} [CommRing R] {n : ℕ}
    (G F : MvPolynomial (Fin n) R) :
    MvPolynomial.map (Polynomial.evalRingHom 0)
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F)=G := by
  let phi : Polynomial R →+* R:=Polynomial.evalRingHom 0
  have hX : phi Polynomial.X=0:=by simp [phi]
  have hComp : phi.comp Polynomial.C=RingHom.id R := by ext a;simp [phi]
  change MvPolynomial.map phi _=_
  simp only [map_add,map_mul,map_sub,map_one,MvPolynomial.map_C,hX,map_zero,sub_zero,
    one_mul,zero_mul,add_zero,MvPolynomial.map_map,hComp,MvPolynomial.map_id]
lemma homotopy_formal_root_unique {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (r : Fin n → R)
    (hRoot : ∀ i,MvPolynomial.eval r (G i)=0)
    (hJac : IsUnit (Matrix.of
      (fun i j : Fin n=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      ∀ i,MvPolynomial.aeval rho
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 := by
  let H : Fin n → MvPolynomial (Fin n) (Polynomial R):=fun i=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
  let phi : Polynomial R →+* R:=Polynomial.evalRingHom 0
  have hMap : ∀ i,MvPolynomial.map phi (H i)=G i:=fun i=>homotopy_specialization_zero (G i) (F i)
  have hEval (p : MvPolynomial (Fin n) (Polynomial R)) :
      MvPolynomial.eval₂ phi r p=MvPolynomial.eval r (MvPolynomial.map phi p) := by
    rw [MvPolynomial.eval_map]
  have hZero : ∀ i,MvPolynomial.eval₂ phi r (H i)=0 := by
    intro i
    rw [hEval,hMap]
    exact hRoot i
  have hUnit : IsUnit (MvPolynomial.eval₂ phi r
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det) := by
    rw [hEval,polynomial_jacobian_base_change]
    simp_rw [hMap]
    rw [RingHom.map_det]
    exact hJac
  exact formal_root_at_constant_point H r hZero hUnit
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_tuple_homotopy_product_proof {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ lift : ((i : Fin n) → A i) → Fin n → PowerSeries ℚ,
      (∀ c,(∀ i,PowerSeries.constantCoeff (lift c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i,MvPolynomial.aeval (lift c)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
      Function.Injective lift ∧
      ∀ (S : Finset (Fin n → PowerSeries ℚ)),
        S.card=(∏ i : Fin n,(A i).card) →
        (∀ rho∈S,
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) →
        ∀ f : (Fin n → PowerSeries ℚ) → Polynomial ℚ,
          (∏ rho∈S,f rho)=∏ c : ((i : Fin n) → A i),f (lift c) := by
  classical
  have hInitialRoot (c : (i : Fin n) → A i) :
      ∀ i,MvPolynomial.eval (initialRootCoordinates (fun k=>c k)) (initialAffineSystemEquation (A i))=0 := by
    have h:=(initial_system_roots_all_extensions (K:=ℚ) A hA).1
      (initialRootCoordinates (fun k=>c k))
    have hh:=h.mpr ⟨(fun k=>c k),(fun k=>(c k).property),
      by simp only [Algebra.algebraMap_self,RingHom.id_apply]⟩
    simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using hh
  have hInitialJac (c : (i : Fin n) → A i) :
      IsUnit (Matrix.of (fun i j : Fin n=>MvPolynomial.eval
        (initialRootCoordinates (fun k=>c k)) (MvPolynomial.pderiv j (initialAffineSystemEquation (A i))))).det := by
    exact isUnit_iff_ne_zero.mpr
      (initial_system_jacobian_nonsingular A hA (fun k=>c k) (fun k=>(c k).property)).2.1
  have hExists (c : (i : Fin n) → A i):=
    homotopy_formal_root_unique (fun i=>initialAffineSystemEquation (A i)) F
      (initialRootCoordinates (fun k=>c k)) (hInitialRoot c) (hInitialJac c)
  let lift : ((i : Fin n) → A i) → Fin n → PowerSeries ℚ:=
    fun c=>Classical.choose (hExists c).exists
  have hLift (c : (i : Fin n) → A i) :
      (∀ i,PowerSeries.constantCoeff (lift c i)=initialRootCoordinates (fun k=>c k) i) ∧
      ∀ i,MvPolynomial.aeval (lift c)
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 :=
    Classical.choose_spec (hExists c).exists
  have hInject : Function.Injective lift := by
    intro c d hcd
    have hPoints : initialRootCoordinates (fun k=>c k)=initialRootCoordinates (fun k=>d k) := by
      funext i
      calc
        initialRootCoordinates (fun k=>c k) i=PowerSeries.constantCoeff (lift c i):=((hLift c).1 i).symm
        _ =PowerSeries.constantCoeff (lift d i):=congrArg (fun s : Fin n → PowerSeries ℚ=>
          PowerSeries.constantCoeff (s i)) hcd
        _ =initialRootCoordinates (fun k=>d k) i:=(hLift d).1 i
    have hDistinct:=(initial_system_roots_all_extensions (K:=ℚ) A hA).2
      (fun k=>c k) (fun k=>d k) (fun k=>(c k).property) (fun k=>(d k).property)
      (by simpa only [Algebra.algebraMap_self,RingHom.id_apply] using hPoints)
    funext i
    exact Subtype.ext (congrFun hDistinct i)
  refine ⟨lift,hLift,hInject,?_⟩
  intro S hSCard hS f
  have hSubset : S ⊆ Finset.univ.image lift := by
    intro rho hrho
    obtain ⟨hRoot,r,hr,hConst⟩:=hS rho hrho
    let c : (i : Fin n) → A i:=fun i=>⟨r i,hr i⟩
    have hProp :
        (∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 := ⟨hConst,hRoot⟩
    have hEq : rho=lift c:=(hExists c).unique hProp (hLift c)
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hEq.symm⟩
  have hCard : (Finset.univ.image lift).card=∏ i : Fin n,(A i).card := by
    rw [Finset.card_image_of_injective _ hInject,Finset.card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
  have hEq : S=Finset.univ.image lift :=
    Finset.eq_of_subset_of_card_le hSubset (by rw [hCard,hSCard])
  rw [hEq,Finset.prod_image hInject.injOn]
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ lift : ((i : Fin n) → A i) → Fin n → PowerSeries ℚ,
      (∀ c,(∀ i,PowerSeries.constantCoeff (lift c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i,MvPolynomial.aeval (lift c)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
      Function.Injective lift ∧
      ∀ (S : Finset (Fin n → PowerSeries ℚ)),
        S.card=(∏ i : Fin n,(A i).card) →
        (∀ rho∈S,
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) →
        ∀ f : (Fin n → PowerSeries ℚ) → Polynomial ℚ,
          (∏ rho∈S,f rho)=∏ c : ((i : Fin n) → A i),f (lift c) := by
  exact initial_tuple_homotopy_product_proof A hA F
