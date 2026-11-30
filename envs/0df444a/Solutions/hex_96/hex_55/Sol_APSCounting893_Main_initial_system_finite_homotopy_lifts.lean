-- Prove2me | solution 1 for APSCounting893.Main.initial_system_finite_homotopy_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:22:06.512742+00:00
-- url     : https://prove2.me/submissions/1ab6dec8-7129-4a3f-b537-cf51ef49e4e3

import Theorems.hex_5d.hex_10.Thm_APSCounting893_Main_finite_homotopy_root_lifts
import Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
import Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_system_finite_homotopy_lifts_proof {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ P : Finset (Fin n → PowerSeries ℚ),
      P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ rho : Fin n → PowerSeries ℚ,
        rho∈P ↔
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ j,PowerSeries.constantCoeff (rho j)=initialRootCoordinates r j := by
  classical
  let S : Finset (Fin n → ℚ):=Finset.univ.image
    (fun c : (i : Fin n) → A i=>initialRootCoordinates (fun i=>c i))
  have hS : ∀ x : Fin n → ℚ,
      x∈S ↔ ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧ x=initialRootCoordinates r := by
    intro x
    constructor
    · intro hx
      obtain ⟨c,hc,hcx⟩:=Finset.mem_image.mp hx
      exact ⟨(fun i=>c i),(fun i=>(c i).property),hcx.symm⟩
    · rintro ⟨r,hr,rfl⟩
      exact Finset.mem_image.mpr ⟨(fun i=>⟨r i,hr i⟩),Finset.mem_univ _,rfl⟩
  have hInject : Function.Injective
      (fun c : (i : Fin n) → A i=>initialRootCoordinates (fun i=>c i)) := by
    intro c d hcd
    have h:= (initial_system_roots_all_extensions (K:=ℚ) A hA).2
      (fun i=>c i) (fun i=>d i) (fun i=>(c i).property) (fun i=>(d i).property)
    have he : (fun j=>algebraMap ℚ ℚ (initialRootCoordinates (fun i=>c i) j))=
        (fun j=>algebraMap ℚ ℚ (initialRootCoordinates (fun i=>d i) j)) := by
      simpa only [Algebra.algebraMap_self,RingHom.id_apply] using hcd
    have he' := h he
    funext i
    apply Subtype.ext
    exact congrFun he' i
  have hCard : S.card=∏ i : Fin n,(A i).card := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hInject,Finset.card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
  have hRoots : ∀ x∈S,∀ i,MvPolynomial.eval x (initialAffineSystemEquation (A i))=0 := by
    intro x hx
    obtain ⟨r,hr,rfl⟩:=(hS x).mp hx
    have h:=(initial_system_roots_all_extensions (K:=ℚ) A hA).1
      (initialRootCoordinates r)
    have hh:=h.mpr ⟨r,hr,by simp only [Algebra.algebraMap_self,RingHom.id_apply]⟩
    simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using hh
  have hJac : ∀ x∈S,IsUnit (Matrix.of (fun i j : Fin n=>MvPolynomial.eval x
      (MvPolynomial.pderiv j (initialAffineSystemEquation (A i))))).det := by
    intro x hx
    obtain ⟨r,hr,rfl⟩:=(hS x).mp hx
    have h:=(initial_system_jacobian_nonsingular A hA r hr).2.1
    apply isUnit_iff_ne_zero.mpr
    exact h
  obtain ⟨P,hPCard,hP⟩:=finite_homotopy_root_lifts
    (fun i=>initialAffineSystemEquation (A i)) F S hRoots hJac
  refine ⟨P,hPCard.trans hCard,?_⟩
  intro rho
  rw [hP,hS]
  constructor
  · rintro ⟨hr,⟨r,hm,he⟩⟩
    exact ⟨hr,r,hm,fun j=>congrFun he j⟩
  · rintro ⟨hr,r,hm,he⟩
    exact ⟨hr,r,hm,funext he⟩
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ P : Finset (Fin n → PowerSeries ℚ),
      P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ rho : Fin n → PowerSeries ℚ,
        rho∈P ↔
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ j,PowerSeries.constantCoeff (rho j)=initialRootCoordinates r j := by
  exact initial_system_finite_homotopy_lifts_proof A hA F
