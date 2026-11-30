-- Prove2me | solution 1 for APSCounting893.Main.normalized_implicit_coefficient_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:27:09.393302+00:00
-- url     : https://prove2.me/submissions/f40d0741-e108-4fbb-bd30-1f4c98352a63

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
def HasCoefficientWeightFloor {K σ : Type} [CommSemiring K] (w : σ → ℕ)
    (p : MvPolynomial σ K) (d : ℕ) : Prop :=
  ∀ e ∈ p.support,d ≤ Finsupp.weight w e
lemma HasCoefficientWeightFloor.zero_bound {K σ : Type} [CommSemiring K] (w : σ → ℕ)
    (p : MvPolynomial σ K) : HasCoefficientWeightFloor w p 0 := by
  intro e he
  exact Nat.zero_le _
lemma HasCoefficientWeightFloor.mul {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p q : MvPolynomial σ K} {a b : ℕ}
    (hp : HasCoefficientWeightFloor w p a) (hq : HasCoefficientWeightFloor w q b) :
    HasCoefficientWeightFloor w (p*q) (a+b) := by
  classical
  intro e he
  by_contra hn
  have hz : (p*q).coeff e=0 := by
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    by_cases hu : p.coeff u=0
    · simp only [hu,zero_mul]
    by_cases hv : q.coeff v=0
    · simp only [hv,mul_zero]
    have hA:=hp u (MvPolynomial.mem_support_iff.mpr hu)
    have hB:=hq v (MvPolynomial.mem_support_iff.mpr hv)
    have hEq : u+v=e := Finset.mem_antidiagonal.mp huv
    have hh:=Nat.add_le_add hA hB
    rw [←map_add,hEq] at hh
    exact (hn hh).elim
  exact MvPolynomial.mem_support_iff.mp he hz
lemma HasCoefficientWeightFloor.pow {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p : MvPolynomial σ K} {a : ℕ} (hp : HasCoefficientWeightFloor w p a) (k : ℕ) :
    HasCoefficientWeightFloor w (p^k) (a*k) := by
  induction k with
  | zero=>simpa using HasCoefficientWeightFloor.zero_bound w (1 : MvPolynomial σ K)
  | succ k ih=>simpa only [pow_succ,Nat.mul_succ] using ih.mul hp
lemma HasCoefficientWeightFloor.prod {K σ ι : Type} [CommSemiring K] {w : σ → ℕ}
    (s : Finset ι) (P : ι → MvPolynomial σ K) (a : ι → ℕ)
    (h : ∀ i ∈ s,HasCoefficientWeightFloor w (P i) (a i)) :
    HasCoefficientWeightFloor w (∏ i ∈ s,P i) (∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using HasCoefficientWeightFloor.zero_bound w (1 : MvPolynomial σ K)
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
lemma HasCoefficientWeightFloor.X {K σ : Type} [CommSemiring K] (w : σ → ℕ) (i : σ) :
    HasCoefficientWeightFloor w (MvPolynomial.X i : MvPolynomial σ K) (w i) := by
  classical
  intro e he
  have hz : Finsupp.single i 1=e := by
    by_contra hn
    have hh:=MvPolynomial.mem_support_iff.mp he
    exact hh (by simp only [MvPolynomial.coeff_X,if_neg hn])
  rw [←hz,Finsupp.weight_single]
  simp
lemma HasCoefficientWeightFloor.coeff_eq_zero {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p : MvPolynomial σ K} {a : ℕ} (hp : HasCoefficientWeightFloor w p a)
    (e : σ →₀ ℕ) (he : Finsupp.weight w e < a) : p.coeff e=0 := by
  by_contra hn
  exact (Nat.not_le_of_gt he) (hp e (MvPolynomial.mem_support_iff.mpr hn))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicitCoefficient_target_weight {n : ℕ} (N : ℕ) (b : Fin n →₀ ℕ) :
    Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1))
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=2*N+b.sum (fun _ k=>k) := by
  classical
  rw [map_add,Finsupp.weight_single]
  simp only [Fin.cases_zero,smul_eq_mul]
  have hh : Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) (b.mapDomain Fin.succ)=b.sum (fun _ k=>k) := by
    rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj (Fin.succ_injective n)]
    simp only [Fin.cases_succ,smul_eq_mul,mul_one]
  rw [hh,Nat.mul_comm N 2]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicit_coefficient_cutoff_proof {K : Type} [CommSemiring K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hP : ∀ j e,e ∈ (P j).support →
      2 ≤ Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  classical
  let w : Fin (n+1) → ℕ:=Fin.cases 2 (fun _=>1)
  have hProd : HasCoefficientWeightFloor w (∏ j : Fin n,(P j)^(b j))
      (2*b.sum (fun _ k=>k)) := by
    have hh:=HasCoefficientWeightFloor.prod Finset.univ (fun j=>(P j)^(b j))
      (fun j=>2*b j) (fun j _=>(show HasCoefficientWeightFloor w (P j) 2 from hP j).pow (b j))
    rw [b.sum_fintype (fun _ k=>k) (fun _=>rfl),Finset.mul_sum]
    exact hh
  have hX : HasCoefficientWeightFloor w (MvPolynomial.X i.succ : MvPolynomial (Fin (n+1)) K) 1 := by
    simpa only [w,Fin.cases_succ] using HasCoefficientWeightFloor.X (K:=K) w i.succ
  have hFull : HasCoefficientWeightFloor w
      (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta) (1+2*b.sum (fun _ k=>k)) := by
    simpa only [add_zero] using (hX.mul hProd).mul (HasCoefficientWeightFloor.zero_bound w Delta)
  apply hFull.coeff_eq_zero
  change Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1))
    (Finsupp.single 0 N+b.mapDomain Fin.succ) < 1+2*b.sum (fun _ k=>k)
  rw [implicitCoefficient_target_weight]
  omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicitCoefficient_weight_floor_of_normalized {K : Type} [CommSemiring K] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) K) (hZero : P.coeff 0=0)
    (hLinear : ∀ i : Fin n,P.coeff (Finsupp.single i.succ 1)=0) :
    HasCoefficientWeightFloor (Fin.cases 2 (fun _ : Fin n=>1)) P 2 := by
  classical
  intro e he
  by_contra hn
  have hWt : Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e < 2 := by omega
  have hDeg : e.sum (fun _ k=>k) ≤ Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e := by
    rw [Finsupp.weight_eq_sum,e.sum_fintype (fun _ k=>k) (fun _=>rfl)]
    apply Finset.sum_le_sum
    intro i hi
    have hOne : 1 ≤ Fin.cases 2 (fun _ : Fin n=>1) i := by
      refine Fin.cases (by simp) (fun j=>by simp) i
    simpa only [smul_eq_mul,mul_one] using Nat.mul_le_mul_left (e i) hOne
  have hCases : e.sum (fun _ k=>k)=0 ∨ e.sum (fun _ k=>k)=1 := by omega
  rcases hCases with h0|h1
  · have hz : e=0 := (Finsupp.degree_eq_zero_iff e).mp h0
    subst e
    exact MvPolynomial.mem_support_iff.mp he hZero
  · obtain ⟨k,rfl⟩:=(Finsupp.sum_eq_one_iff e).mp h1
    revert hWt he
    refine Fin.cases ?_ (fun i=>?_) k
    · intro he hWt
      simp only [Finsupp.weight_single,Fin.cases_zero,one_smul] at hWt
      omega
    · intro he hWt
      exact MvPolynomial.mem_support_iff.mp he (hLinear i)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_coefficient_cutoff_proof {K : Type} [CommSemiring K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(P j).coeff 0=0)
    (hLinear : ∀ j i : Fin n,(P j).coeff (Finsupp.single i.succ 1)=0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  exact implicit_coefficient_cutoff_proof P Delta
    (fun j=>implicitCoefficient_weight_floor_of_normalized (P j) (hZero j) (hLinear j)) i N b hLarge
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_coefficient_truncation_proof {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(H j).coeff 0=0)
    (hJac : ∀ j k : Fin n,(H j).coeff (Finsupp.single k.succ 1)=if j=k then 1 else 0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  classical
  apply normalized_implicit_coefficient_cutoff_proof (fun j=>H j-MvPolynomial.X j.succ) Delta
    (fun j=>by simp [MvPolynomial.coeff_sub,hZero]) ?_ i N b hLarge
  intro j k
  simp only [MvPolynomial.coeff_sub,hJac,MvPolynomial.coeff_X]
  have he : (Finsupp.single j.succ 1 : Fin (n+1) →₀ ℕ)=Finsupp.single k.succ 1 ↔ j=k := by
    constructor
    · intro h
      exact (Fin.succ_injective n) ((Finsupp.single_left_injective (by decide : (1 : ℕ)≠0)) h)
    · intro h
      subst k
      rfl
  simp only [he,sub_self]
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(H j).coeff 0=0)
    (hJac : ∀ j k : Fin n,(H j).coeff (Finsupp.single k.succ 1)=if j=k then 1 else 0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  exact normalized_implicit_coefficient_truncation_proof H Delta hZero hJac i N b hLarge
