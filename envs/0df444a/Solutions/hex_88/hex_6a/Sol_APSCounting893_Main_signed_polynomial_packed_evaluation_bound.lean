-- Prove2me | solution 1 for APSCounting893.Main.signed_polynomial_packed_evaluation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:51:38.709564+00:00
-- url     : https://prove2.me/submissions/0a63c615-7896-4822-869e-b26af52e64db

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main

lemma bounded_natural_digits_block (B : ℕ) (hB : 0<B) (a : List ℕ)
    (ha : ∀ x ∈ a,x<B) (q : ℕ) :
    Nat.ofDigits B a/B^q%B=a.getD q 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop q hB a ha,Nat.ofDigits_mod_eq_head!]
  have hHead : (a.drop q).head! = a.getD q 0 := by
    simp only [List.head!_eq_head?_getD,List.head?_drop,List.getD]
    rfl
  rw [hHead]
  apply Nat.mod_eq_of_lt
  by_cases hq : q<a.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact ha _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hB
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

lemma ofDigits_range_map (B N : ℕ) (a : ℕ → ℕ) :
    Nat.ofDigits B ((List.range N).map a)=∑ i ∈ Finset.range N,a i*B^i := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,ih]
    simp only [List.map_singleton,Nat.ofDigits_singleton,List.length_map,List.length_range,Finset.sum_range_succ]
    rw [Nat.mul_comm (B^N)]
lemma naturalPolynomial_eval_ofDigits (p : Polynomial ℕ) (B N : ℕ) (hN : p.natDegree<N) :
    p.eval B=Nat.ofDigits B ((List.range N).map p.coeff) := by
  rw [Polynomial.eval_eq_sum_range' hN,ofDigits_range_map]
lemma naturalPolynomial_coeff_block (p : Polynomial ℕ) (B : ℕ) (hB : 0<B)
    (hCoeff : ∀ i,p.coeff i<B) (q : ℕ) :
    p.eval B/B^q%B=p.coeff q := by
  rw [naturalPolynomial_eval_ofDigits p B (p.natDegree+1) (by omega),
    bounded_natural_digits_block B hB _ (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hCoeff i)]
  by_cases hq : q<p.natDegree+1
  · rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp only [List.getElem_map,List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using (by omega : p.natDegree+1≤q))]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main

def shiftedCoefficientDigits (p : Polynomial ℤ) (H N : ℕ) : List ℕ :=
  (List.range N).map (fun i=>(p.coeff i+(H : ℤ)).toNat)
noncomputable def shiftedPolynomialValue (p : Polynomial ℤ) (B H N : ℕ) : ℤ :=
  p.eval (B : ℤ)+(H : ℤ)*∑ i ∈ Finset.range N,(B : ℤ)^i

lemma shiftedPolynomialValue_eq_digits (p : Polynomial ℤ) (B H N : ℕ)
    (hN : p.natDegree<N) (hLower : ∀ i < N,-(H : ℤ)≤p.coeff i) :
    shiftedPolynomialValue p B H N=((Nat.ofDigits B (shiftedCoefficientDigits p H N) : ℕ) : ℤ) := by
  unfold shiftedPolynomialValue shiftedCoefficientDigits
  rw [ofDigits_range_map,Polynomial.eval_eq_sum_range' hN,Finset.mul_sum,←Finset.sum_add_distrib,
    Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by have hh:=hLower i (Finset.mem_range.mp hi);omega)]
  ring
lemma shiftedCoefficientDigits_lt (p : Polynomial ℤ) (B H N : ℕ)
    (hLower : ∀ i < N,-(H : ℤ)≤p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ)<(B : ℤ)) :
    ∀ x ∈ shiftedCoefficientDigits p H N,x<B := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hLow:=hLower i (List.mem_range.mp hi)
  have hUp:=hUpper i (List.mem_range.mp hi)
  exact (Int.toNat_lt (by omega : 0≤p.coeff i+(H : ℤ))).mpr hUp
lemma signedPolynomial_coeff_block (p : Polynomial ℤ) (B H N : ℕ) (hB : 0<B)
    (hN : p.natDegree<N)
    (hLower : ∀ i < N,-(H : ℤ)≤p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ)<(B : ℤ)) (q : ℕ) (hq : q<N) :
    (((shiftedPolynomialValue p B H N).toNat/B^q%B : ℕ) : ℤ)-(H : ℤ)=p.coeff q := by
  rw [shiftedPolynomialValue_eq_digits p B H N hN hLower,Int.toNat_natCast,
    bounded_natural_digits_block B hB _ (shiftedCoefficientDigits_lt p B H N hLower hUpper)]
  unfold shiftedCoefficientDigits
  rw [List.getD_eq_getElem _ _ (by simpa using hq)]
  simp only [List.getElem_map,List.getElem_range]
  rw [Int.toNat_of_nonneg (by have hh:=hLower q hq;omega)]
  omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma signedPolynomial_packed_bound (p : Polynomial ℤ) (B H N : ℕ) (hB : 1 < B)
    (hN : p.natDegree < N) (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) :
    0 ≤ shiftedPolynomialValue p B H N ∧
      (shiftedPolynomialValue p B H N).toNat < B^N := by
  rw [shiftedPolynomialValue_eq_digits p B H N hN hLower]
  constructor
  · exact Nat.cast_nonneg _
  · rw [Int.toNat_natCast]
    have hh := Nat.ofDigits_lt_base_pow_length hB
      (shiftedCoefficientDigits_lt p B H N hLower hUpper)
    simpa only [shiftedCoefficientDigits,List.length_map,List.length_range] using hh
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution
    (p : Polynomial ℤ) (B H N : ℕ) (hB : 1 < B) (hN : p.natDegree < N)
    (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) :
    let W : ℤ := p.eval (B : ℤ)+(H : ℤ)*∑ i ∈ Finset.range N,(B : ℤ)^i
    0 ≤ W ∧ W.toNat < B^N := by
  exact signedPolynomial_packed_bound p B H N hB hN hLower hUpper
