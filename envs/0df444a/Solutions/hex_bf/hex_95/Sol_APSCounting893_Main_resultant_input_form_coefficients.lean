-- Prove2me | solution 1 for APSCounting893.Main.resultant_input_form_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:51.983694+00:00
-- url     : https://prove2.me/submissions/7081b518-a04c-4e8c-8804-f105b3f8a59c

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_fd.hex_8b.Thm_APSCounting893_Main_homogenized_perturbation_coefficient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main

noncomputable def auxiliaryEquation {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) : MvPolynomial (Fin (n+(n+1))) (MvPolynomial (Fin 4) K) :=
  Fin.addCases
    (fun j => MvPolynomial.X (j.natAdd n) -
      MvPolynomial.rename (fun i : Fin n => i.castAdd (n+1)) (MvPolynomial.map MvPolynomial.C (F j)))
    (fun j => MvPolynomial.X (j.castSucc.natAdd n) -
      MvPolynomial.C (MvPolynomial.C (c j)) * MvPolynomial.X ((Fin.last n).natAdd n) -
      MvPolynomial.C (MvPolynomial.C (alpha j) * MvPolynomial.X 2)) (Fin.cast (Nat.add_comm _ _) i)

lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

noncomputable def auxiliaryHForm {K : Type} [CommRing K] {n : ℕ} (lambda : Fin (n+1) → K) :
    MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K) :=
  MvPolynomial.C (MvPolynomial.X 3) * MvPolynomial.X 0 ^ 2 -
    MvPolynomial.X 0 * (∑ j : Fin (n+1),
      MvPolynomial.C (MvPolynomial.C (lambda j)) * MvPolynomial.X (j.natAdd n).succ) +
    ∑ j : Fin (n+(n+1)),
      MvPolynomial.C (MvPolynomial.X 1 ^ (j.val+1)) * MvPolynomial.X j.succ ^ 2

lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma castAddExponent_eq_iff {n m : ℕ} (a : Fin (n+m) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ i,e i=a (i.castAdd m)) :
    e.mapDomain (fun i=>i.castAdd m)=a ↔ ∀ j : Fin m,a (j.natAdd n)=0 := by
  classical
  have hOutside (j : Fin m) : (e.mapDomain (fun i=>i.castAdd m)) (j.natAdd n)=0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i,h⟩
    have hh:=congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
    omega
  constructor
  · intro h j
    rw [←h,hOutside]
  · intro h
    apply Finsupp.ext
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [Finsupp.mapDomain_apply (Fin.castAdd_injective n m) e j,he]
    · rw [hOutside,h]
lemma renamedPolynomial_coefficient_lookup {K : Type} [CommRing K] {n m : ℕ}
    (p : MvPolynomial (Fin n) K) (a : Fin (n+m) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ i,e i=a (i.castAdd m)) :
    (MvPolynomial.rename (fun i=>i.castAdd m) p).coeff a=
      if ∀ j : Fin m,a (j.natAdd n)=0 then p.coeff e else 0 := by
  classical
  by_cases h : ∀ j : Fin m,a (j.natAdd n)=0
  · rw [if_pos h,←(castAddExponent_eq_iff a e he).mpr h]
    exact MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective n m) p e
  · rw [if_neg h]
    apply MvPolynomial.coeff_rename_eq_zero
    intro f hf
    have hfe : f=e := by
      apply Finsupp.ext
      intro i
      have hh:=congrArg (fun v : Fin (n+m) →₀ ℕ=>v (i.castAdd m)) hf
      rw [Finsupp.mapDomain_apply (Fin.castAdd_injective n m) f i] at hh
      exact hh.trans (he i).symm
    subst f
    exact (h ((castAddExponent_eq_iff a e he).mp hf)).elim
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma auxiliaryEquation_coefficient_lookup {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) (a : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ j,e j=a (j.castAdd (n+1))) :
    (auxiliaryEquation F c alpha i).coeff a=
      Fin.addCases
        (fun j : Fin (n+1)=>
          (if Finsupp.single (j.natAdd n) 1=a then 1 else 0)-
          (if ∀ k : Fin (n+1),a (k.natAdd n)=0 then MvPolynomial.C ((F j).coeff e) else 0))
        (fun j : Fin n=>
          (if Finsupp.single (j.castSucc.natAdd n) 1=a then 1 else 0)-
          (if Finsupp.single ((Fin.last n).natAdd n) 1=a then MvPolynomial.C (c j) else 0)-
          (if 0=a then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
        (Fin.cast (Nat.add_comm _ _) i) := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · simp only [Fin.addCases_left,MvPolynomial.coeff_sub]
    rw [renamedPolynomial_coefficient_lookup _ a e he,MvPolynomial.coeff_map]
    simp only [MvPolynomial.coeff_X]
  · simp only [Fin.addCases_right,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X,MvPolynomial.coeff_C]
    simp only [mul_ite,mul_one,mul_zero]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma perturbed_equation_coefficient_lookup (F : RawMap) (c alpha : Affine ℂ F.n)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1)))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ) (b : Fin (F.n+(F.n+1)) →₀ ℕ) (e : Fin F.n →₀ ℕ)
    (hb : ∀ j,b j=a j.succ) (he : ∀ j,e j=b (j.castAdd (F.n+1))) :
    (perturbedEquation F c alpha degrees i).coeff a=
      (if a 0=degrees i-b.sum (fun _ k=>k) then
        Fin.addCases
          (fun j : Fin (F.n+1)=>
            (if Finsupp.single (j.natAdd F.n) 1=b then 1 else 0)-
            (if ∀ k : Fin (F.n+1),b (k.natAdd F.n)=0 then MvPolynomial.C ((F.F j).coeff e) else 0))
          (fun j : Fin F.n=>
            (if Finsupp.single (j.castSucc.natAdd F.n) 1=b then 1 else 0)-
            (if Finsupp.single ((Fin.last F.n).natAdd F.n) 1=b then MvPolynomial.C (c j) else 0)-
            (if 0=b then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0)+
      (if Finsupp.single i.succ (degrees i)=a then MvPolynomial.X 0 else 0) := by
  unfold perturbedEquation homogenizedEquation
  rw [homogenized_perturbation_coefficient _ _ _ _ a b hb]
  rw [equationWithAux_eq_auxiliaryEquation,
    auxiliaryEquation_coefficient_lookup F.F c alpha i b e he]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma separating_form_coefficient_lookup (F : RawMap) (lambda : Affine ℂ (F.n+1))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ) :
    (HForm F lambda).coeff a=
      (if Finsupp.single 0 2=a then MvPolynomial.X 3 else 0)-
      (∑ j : Fin (F.n+1),
        if Finsupp.single 0 1+Finsupp.single (j.natAdd F.n).succ 1=a
        then MvPolynomial.C (lambda j) else 0)+
      (∑ j : Fin (F.n+(F.n+1)),
        if Finsupp.single j.succ 2=a then MvPolynomial.X 1^(j.val+1) else 0) := by
  classical
  have hLinear (j : Fin (F.n+1)) :
      (MvPolynomial.X 0 : MvPolynomial (Fin (F.n+(F.n+1)+1)) Aux)*(MvPolynomial.C (MvPolynomial.C (lambda j))*MvPolynomial.X (j.natAdd F.n).succ)=
        MvPolynomial.monomial (Finsupp.single 0 1+Finsupp.single (j.natAdd F.n).succ 1) (MvPolynomial.C (lambda j)) := by
    rw [MvPolynomial.X,MvPolynomial.X,MvPolynomial.C_mul_monomial,MvPolynomial.monomial_mul]
    simp only [mul_one,one_mul]
  unfold HForm
  rw [MvPolynomial.coeff_add,MvPolynomial.coeff_sub,Finset.mul_sum,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.C_mul_X_pow_eq_monomial,hLinear,MvPolynomial.coeff_monomial]
end APSCounting893.Main
end Component_5

section Component_6
namespace APSCounting893.Main
lemma resultant_input_form_coefficients_proof :
    (∀ (F : RawMap) (c alpha : Affine ℂ F.n)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1)))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ) (b : Fin (F.n+(F.n+1)) →₀ ℕ) (e : Fin F.n →₀ ℕ)
    (hb : ∀ j,b j=a j.succ) (he : ∀ j,e j=b (j.castAdd (F.n+1))),
    (perturbedEquation F c alpha degrees i).coeff a=
      (if a 0=degrees i-b.sum (fun _ k=>k) then
        Fin.addCases
          (fun j : Fin (F.n+1)=>
            (if Finsupp.single (j.natAdd F.n) 1=b then 1 else 0)-
            (if ∀ k : Fin (F.n+1),b (k.natAdd F.n)=0 then MvPolynomial.C ((F.F j).coeff e) else 0))
          (fun j : Fin F.n=>
            (if Finsupp.single (j.castSucc.natAdd F.n) 1=b then 1 else 0)-
            (if Finsupp.single ((Fin.last F.n).natAdd F.n) 1=b then MvPolynomial.C (c j) else 0)-
            (if 0=b then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0)+
      (if Finsupp.single i.succ (degrees i)=a then MvPolynomial.X 0 else 0)) ∧
    (∀ (F : RawMap) (lambda : Affine ℂ (F.n+1))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ),
    (HForm F lambda).coeff a=
      (if Finsupp.single 0 2=a then MvPolynomial.X 3 else 0)-
      (∑ j : Fin (F.n+1),
        if Finsupp.single 0 1+Finsupp.single (j.natAdd F.n).succ 1=a
        then MvPolynomial.C (lambda j) else 0)+
      (∑ j : Fin (F.n+(F.n+1)),
        if Finsupp.single j.succ 2=a then MvPolynomial.X 1^(j.val+1) else 0)) := by
  exact ⟨perturbed_equation_coefficient_lookup,separating_form_coefficient_lookup⟩
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution :
    (∀ (F : RawMap) (c alpha : Affine ℂ F.n)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1)))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ) (b : Fin (F.n+(F.n+1)) →₀ ℕ) (e : Fin F.n →₀ ℕ)
    (hb : ∀ j,b j=a j.succ) (he : ∀ j,e j=b (j.castAdd (F.n+1))),
    (perturbedEquation F c alpha degrees i).coeff a=
      (if a 0=degrees i-b.sum (fun _ k=>k) then
        Fin.addCases
          (fun j : Fin (F.n+1)=>
            (if Finsupp.single (j.natAdd F.n) 1=b then 1 else 0)-
            (if ∀ k : Fin (F.n+1),b (k.natAdd F.n)=0 then MvPolynomial.C ((F.F j).coeff e) else 0))
          (fun j : Fin F.n=>
            (if Finsupp.single (j.castSucc.natAdd F.n) 1=b then 1 else 0)-
            (if Finsupp.single ((Fin.last F.n).natAdd F.n) 1=b then MvPolynomial.C (c j) else 0)-
            (if 0=b then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0)+
      (if Finsupp.single i.succ (degrees i)=a then MvPolynomial.X 0 else 0)) ∧
    (∀ (F : RawMap) (lambda : Affine ℂ (F.n+1))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ),
    (HForm F lambda).coeff a=
      (if Finsupp.single 0 2=a then MvPolynomial.X 3 else 0)-
      (∑ j : Fin (F.n+1),
        if Finsupp.single 0 1+Finsupp.single (j.natAdd F.n).succ 1=a
        then MvPolynomial.C (lambda j) else 0)+
      (∑ j : Fin (F.n+(F.n+1)),
        if Finsupp.single j.succ 2=a then MvPolynomial.X 1^(j.val+1) else 0)) := by
  exact resultant_input_form_coefficients_proof
