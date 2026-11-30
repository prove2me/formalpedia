-- Prove2me | solution 1 for APSCounting893.Main.finite_homotopy_root_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:15:44.725986+00:00
-- url     : https://prove2.me/submissions/e138fb60-1bed-4073-afe0-9aa31b18af2e

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Theorems.hex_5c.hex_25.Thm_APSCounting893_Main_formal_root_at_constant_point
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
lemma finite_homotopy_root_lifts_proof {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (s : Finset (Fin n → R))
    (hRoots : ∀ r ∈ s,∀ i,MvPolynomial.eval r (G i)=0)
    (hJac : ∀ r ∈ s,IsUnit (Matrix.of
      (fun i j : Fin n=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det) :
    ∃ P : Finset (Fin n → PowerSeries R),
      P.card=s.card ∧
      ∀ rho,rho ∈ P ↔
        (∀ i,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
        (fun i=>PowerSeries.constantCoeff (rho i)) ∈ s := by
  classical
  have hExists (r : s) := homotopy_formal_root_unique G F r.val
    (hRoots r.val r.property) (hJac r.val r.property)
  let lift : s → Fin n → PowerSeries R:=fun r=>Classical.choose (hExists r).exists
  have hLift (r : s) :
      (∀ i,PowerSeries.constantCoeff (lift r i)=r.val i) ∧
      ∀ i,MvPolynomial.aeval (lift r)
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 :=
    Classical.choose_spec (hExists r).exists
  have hInj : Function.Injective lift := by
    intro r u h
    apply Subtype.ext
    funext i
    calc
      r.val i=PowerSeries.constantCoeff (lift r i):=((hLift r).1 i).symm
      _ = PowerSeries.constantCoeff (lift u i):=congrArg
        (fun rho : Fin n → PowerSeries R=>PowerSeries.constantCoeff (rho i)) h
      _ = u.val i:=(hLift u).1 i
  let P:=Finset.univ.image lift
  refine ⟨P,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_coe]
  · intro rho
    constructor
    · intro hRho
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hRho
      refine ⟨(hLift r).2,?_⟩
      have hConst : (fun i=>PowerSeries.constantCoeff (lift r i))=r.val:=funext (hLift r).1
      rw [hConst]
      exact r.property
    · rintro ⟨hRoot,hConst⟩
      let r : s:=⟨fun i=>PowerSeries.constantCoeff (rho i),hConst⟩
      have hProp : (∀ i,PowerSeries.constantCoeff (rho i)=r.val i) ∧
          ∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 := ⟨fun _=>rfl,hRoot⟩
      have hEq : rho=lift r:=(hExists r).unique hProp (hLift r)
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ r,hEq.symm⟩
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (s : Finset (Fin n → R))
    (hRoots : ∀ r ∈ s,∀ i,MvPolynomial.eval r (G i)=0)
    (hJac : ∀ r ∈ s,IsUnit (Matrix.of
      (fun i j : Fin n=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det) :
    ∃ P : Finset (Fin n → PowerSeries R),
      P.card=s.card ∧
      ∀ rho,rho ∈ P ↔
        (∀ i,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
        (fun i=>PowerSeries.constantCoeff (rho i)) ∈ s := by
  exact finite_homotopy_root_lifts_proof G F s hRoots hJac
