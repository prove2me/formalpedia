-- Prove2me | solution 1 for APSCounting893.Main.auxiliary_generator_coefficient_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:01:11.451491+00:00
-- url     : https://prove2.me/submissions/aeae94ea-f539-47a4-ba70-bdc4ce262285

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Theorems.hex_fd.hex_8b.Thm_APSCounting893_Main_homogenized_perturbation_coefficient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma auxiliary_perturbed_symbolic_coefficient {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1)))
    (a : Fin (n+(n+1)+1) →₀ ℕ) (b : Fin (n+(n+1)) →₀ ℕ)
    (e : Fin n →₀ ℕ) (hb : ∀ j, b j = a j.succ)
    (he : ∀ j, e j = b (j.castAdd (n+1))) :
    (auxiliaryPerturbedEquation F c alpha d i).coeff a =
      (if a 0 = d i - b.sum (fun _ k => k) then
        Fin.addCases
          (fun j : Fin (n+1) =>
            (if Finsupp.single (j.natAdd n) 1 = b then 1 else 0) -
            (if ∀ k : Fin (n+1), b (k.natAdd n) = 0 then C ((F j).coeff e) else 0))
          (fun j : Fin n =>
            (if Finsupp.single (j.castSucc.natAdd n) 1 = b then 1 else 0) -
            (if Finsupp.single ((Fin.last n).natAdd n) 1 = b then C (c j) else 0) -
            (if 0 = b then C (alpha j) * X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0) +
      (if Finsupp.single i.succ (d i) = a then X 0 else 0) := by
  classical
  unfold auxiliaryPerturbedEquation
  rw [homogenized_perturbation_coefficient _ _ _ _ a b hb,
    auxiliaryEquation_coefficient_lookup F c alpha i b e he]

lemma auxiliary_separating_symbolic_coefficient {K : Type} [CommRing K] {n : ℕ}
    (lam : Fin (n+1) → K) (a : Fin (n+(n+1)+1) →₀ ℕ) :
    (auxiliaryHForm lam).coeff a =
      (if Finsupp.single 0 2 = a then X 3 else 0) -
      (∑ j : Fin (n+1),
        if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a
          then C (lam j) else 0) +
      (∑ j : Fin (n+(n+1)),
        if Finsupp.single j.succ 2 = a then X 1^(j.val+1) else 0) := by
  classical
  have hLinear (j : Fin (n+1)) :
      (X 0 : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K)) *
        (C (C (lam j)) * X (j.natAdd n).succ) =
      monomial (Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1)
        (C (lam j)) := by
    rw [MvPolynomial.X,MvPolynomial.X,C_mul_monomial,monomial_mul]
    simp only [mul_one,one_mul]
  unfold auxiliaryHForm
  rw [coeff_add,coeff_sub,Finset.mul_sum,coeff_sum,coeff_sum]
  simp only [C_mul_X_pow_eq_monomial,hLinear,coeff_monomial]

lemma generator_coeff_add {R : Type} [CommRing R]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((p+q).coeff u).coeff r = (p.coeff u).coeff r + (q.coeff u).coeff r := by
  rw [coeff_add,Polynomial.coeff_add]
lemma generator_coeff_sub {R : Type} [CommRing R]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((p-q).coeff u).coeff r = (p.coeff u).coeff r - (q.coeff u).coeff r := by
  rw [coeff_sub,Polynomial.coeff_sub]
lemma generator_coeff_zero {R : Type} [CommRing R] (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((0 : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) = 0 := by
  rw [coeff_zero,Polynomial.coeff_zero]
lemma generator_coeff_ite {R : Type} [CommRing R] (h : Prop) [Decidable h]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((if h then p else q).coeff u).coeff r =
      if h then (p.coeff u).coeff r else (q.coeff u).coeff r := by
  split_ifs <;> rfl
lemma generator_coeff_sum {R ι : Type} [CommRing R] (s : Finset ι)
    (p : ι → MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((∑ i ∈ s,p i).coeff u).coeff r = ∑ i ∈ s,(p i |>.coeff u).coeff r := by
  rw [coeff_sum,Polynomial.finsetSum_coeff]

lemma generator_coeff_one {R : Type} [CommRing R] (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((1 : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 ∧ r = 0 then 1 else 0 := by
  classical
  simp only [coeff_one,apply_ite,Polynomial.coeff_one,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_C {R : Type} [CommRing R] (p : Polynomial R)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C p : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 then p.coeff r else 0 := by
  classical
  simp only [coeff_C,apply_ite,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_C_C {R : Type} [CommRing R] (a : R)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C (Polynomial.C a) : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 ∧ r = 0 then a else 0 := by
  classical
  rw [generator_coeff_C]
  simp only [Polynomial.coeff_C]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_X_pow {R : Type} [CommRing R] (i : Fin 4) (d : ℕ)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((((X i : MvPolynomial (Fin 4) (Polynomial R)) ^ d).coeff u).coeff r) =
      if Finsupp.single i d = u ∧ r = 0 then 1 else 0 := by
  classical
  simp only [X_pow_eq_monomial,coeff_monomial,apply_ite,Polynomial.coeff_one,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_X {R : Type} [CommRing R] (i : Fin 4)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((X i : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if Finsupp.single i 1 = u ∧ r = 0 then 1 else 0 := by
  simpa only [pow_one] using generator_coeff_X_pow (R := R) i 1 u r

lemma generator_coeff_C_mul_X {R : Type} [CommRing R] (p : Polynomial R) (i : Fin 4)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C p * X i : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if Finsupp.single i 1 = u then p.coeff r else 0 := by
  classical
  simp only [coeff_C_mul,coeff_X,mul_ite,mul_one,mul_zero,apply_ite,Polynomial.coeff_zero]
  split_ifs <;> simp_all

lemma auxiliary_generator_coefficient_dictionary_proof
    {R : Type} [CommRing R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j, b j = a j.succ) (he : ∀ j, e j = b (j.castAdd (n+1)))
      (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        c alpha d i).coeff a).coeff u).coeff r =
        (if a 0 = d i - b.sum (fun _ k => k) then
          Fin.addCases
            (fun j : Fin (n+1) =>
              (if Finsupp.single (j.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if (∀ k : Fin (n+1), b (k.natAdd n) = 0) ∧ u = 0 ∧ r = 0
                then (F j).coeff e else 0))
            (fun j : Fin n =>
              (if Finsupp.single (j.castSucc.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if Finsupp.single ((Fin.last n).natAdd n) 1 = b ∧ u = 0
                then (c j).coeff r else 0) -
              (if 0 = b ∧ Finsupp.single 2 1 = u then (alpha j).coeff r else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0) +
        (if Finsupp.single i.succ (d i) = a ∧ Finsupp.single 0 1 = u ∧ r = 0
          then 1 else 0)) ∧
    (∀ (a : Fin (n+(n+1)+1) →₀ ℕ) (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryHForm lam).coeff a).coeff u).coeff r =
        (if Finsupp.single 0 2 = a ∧ Finsupp.single 3 1 = u ∧ r = 0 then 1 else 0) -
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a ∧ u = 0
            then (lam j).coeff r else 0) +
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2 = a ∧ Finsupp.single 1 (j.val+1) = u ∧ r = 0
            then 1 else 0)) := by
  classical
  constructor
  · intro i a b e hb he u r
    rw [auxiliary_perturbed_symbolic_coefficient _ c alpha d i a b e hb he]
    generalize Fin.cast (Nat.add_comm _ _) i = j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    all_goals
      simp only [Fin.addCases_left,Fin.addCases_right,generator_coeff_add,generator_coeff_sub,
        generator_coeff_ite,generator_coeff_zero,coeff_map,generator_coeff_one,
        generator_coeff_C_C,generator_coeff_C_mul_X,generator_coeff_C,generator_coeff_X,Polynomial.coeff_C,ite_and]
  · intro a u r
    rw [auxiliary_separating_symbolic_coefficient]
    simp only [generator_coeff_add,generator_coeff_sub,generator_coeff_sum,generator_coeff_ite,
      generator_coeff_zero,generator_coeff_X,generator_coeff_X_pow,generator_coeff_C,ite_and]
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open MvPolynomial
theorem solution
    {R : Type} [CommRing R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j, b j = a j.succ) (he : ∀ j, e j = b (j.castAdd (n+1)))
      (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        c alpha d i).coeff a).coeff u).coeff r =
        (if a 0 = d i - b.sum (fun _ k => k) then
          Fin.addCases
            (fun j : Fin (n+1) =>
              (if Finsupp.single (j.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if (∀ k : Fin (n+1), b (k.natAdd n) = 0) ∧ u = 0 ∧ r = 0
                then (F j).coeff e else 0))
            (fun j : Fin n =>
              (if Finsupp.single (j.castSucc.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if Finsupp.single ((Fin.last n).natAdd n) 1 = b ∧ u = 0
                then (c j).coeff r else 0) -
              (if 0 = b ∧ Finsupp.single 2 1 = u then (alpha j).coeff r else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0) +
        (if Finsupp.single i.succ (d i) = a ∧ Finsupp.single 0 1 = u ∧ r = 0
          then 1 else 0)) ∧
    (∀ (a : Fin (n+(n+1)+1) →₀ ℕ) (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryHForm lam).coeff a).coeff u).coeff r =
        (if Finsupp.single 0 2 = a ∧ Finsupp.single 3 1 = u ∧ r = 0 then 1 else 0) -
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a ∧ u = 0
            then (lam j).coeff r else 0) +
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2 = a ∧ Finsupp.single 1 (j.val+1) = u ∧ r = 0
            then 1 else 0)) := by
  exact auxiliary_generator_coefficient_dictionary_proof F c alpha lam d

