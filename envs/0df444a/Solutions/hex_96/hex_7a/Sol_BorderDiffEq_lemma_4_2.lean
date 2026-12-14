-- Prove2me | solution 1 for BorderDiffEq.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:49:43.350974+00:00
-- url     : https://prove2.me/submissions/76a6afad-c6af-4044-a52e-f3e355a2cff1

import Mathlib
import Definitions.hex_12.hex_b8.Def_BorderDiffEq_wronskian

open BorderDiffEq

namespace P2M_967a1922

open Polynomial

/-- Coefficient of a product at the sum of (variable) degree bounds. -/
lemma coeff_prod_of_natDegree_le' {K : Type} [CommRing K] {ι : Type} (s : Finset ι)
    (p : ι → K[X]) (n : ι → ℕ) (h : ∀ i ∈ s, (p i).natDegree ≤ n i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (p i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    rw [coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s))]
    · rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    · exact (natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The coefficient of the Wronskian at the "expected top degree". -/
lemma coeff_wronskian_top {K : Type} [Field K] {r : ℕ} (f : Fin r → K[X]) :
    (BorderDiffEq.wronskian f).coeff (∑ i, (f i).natDegree - ∑ j : Fin r, (j : ℕ)) =
      (Matrix.of fun i j : Fin r =>
        (f i).leadingCoeff * ((f i).natDegree.descFactorial j : K)).det := by
  unfold BorderDiffEq.wronskian
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, coeff_smul, Matrix.of_apply]
  congr 1
  by_cases h : ∀ j : Fin r, (j : ℕ) ≤ (f (σ j)).natDegree
  · have hN : ∑ i, (f i).natDegree - ∑ j : Fin r, (j : ℕ) =
        ∑ j : Fin r, ((f (σ j)).natDegree - (j : ℕ)) := by
      rw [Finset.sum_tsub_distrib _ (fun j _ => h j)]
      congr 1
      exact (Equiv.sum_comp σ (fun i => (f i).natDegree)).symm
    rw [hN, coeff_prod_of_natDegree_le' _ _ _ (fun j _ => natDegree_iterate_derivative _ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [coeff_iterate_derivative, Nat.sub_add_cancel (h j), nsmul_eq_mul, mul_comm]
    rfl
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (iterate_derivative_eq_zero hj), coeff_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero, mul_zero]

lemma det_descFactorial_ne_zero {K : Type} [Field K] [CharZero K] {r : ℕ} (d : Fin r → ℕ)
    (hd : Function.Injective d) :
    (Matrix.of fun i j : Fin r => ((d i).descFactorial j : K)).det ≠ 0 := by
  have := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (d i : K))
    (fun j => descPochhammer K j) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _)
  simp only [descPochhammer_eval_eq_descFactorial] at this
  rw [← this, Matrix.det_vandermonde_ne_zero_iff]
  intro a b hab
  exact hd (Nat.cast_injective hab)

lemma wronskian_ne_zero_of_injective {K : Type} [Field K] [CharZero K] {r : ℕ}
    (f : Fin r → K[X]) (hf : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i => (f i).natDegree) : BorderDiffEq.wronskian f ≠ 0 := by
  intro h
  have h1 := coeff_wronskian_top f
  rw [h, coeff_zero] at h1
  have h3 : (Matrix.of fun i j : Fin r =>
        (f i).leadingCoeff * ((f i).natDegree.descFactorial j : K)).det =
      (∏ i, (f i).leadingCoeff) *
        (Matrix.of fun i j : Fin r => ((f i).natDegree.descFactorial j : K)).det :=
    Matrix.det_mul_column (fun i => (f i).leadingCoeff)
      (Matrix.of fun i j : Fin r => ((f i).natDegree.descFactorial j : K))
  rw [h3] at h1
  have h2 : (∏ i, (f i).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hf i)
  exact mul_ne_zero h2 (det_descFactorial_ne_zero _ hinj) h1.symm

lemma wronskian_update {K : Type} [Field K] {r : ℕ} (f : Fin r → K[X]) {i k : Fin r}
    (hik : i ≠ k) (c : K) :
    BorderDiffEq.wronskian (Function.update f i (f i - c • f k)) = BorderDiffEq.wronskian f := by
  unfold BorderDiffEq.wronskian
  have : (Matrix.of fun a j : Fin r =>
      derivative^[(j : ℕ)] (Function.update f i (f i - c • f k) a)) =
      Matrix.updateRow (Matrix.of fun a j : Fin r => derivative^[(j : ℕ)] (f a)) i
        ((Matrix.of fun a j : Fin r => derivative^[(j : ℕ)] (f a)) i +
          (-C c) • (Matrix.of fun a j : Fin r => derivative^[(j : ℕ)] (f a)) k) := by
    ext a j : 1
    by_cases ha : a = i
    · subst ha
      simp [Matrix.updateRow_self, smul_eq_C_mul, sub_eq_add_neg]
    · simp [Matrix.updateRow_ne ha, Function.update_of_ne ha]
  rw [this, Matrix.det_updateRow_add_smul_self _ hik]

lemma linIndep_update {K : Type} [Field K] {r : ℕ} (f : Fin r → K[X])
    (hf : LinearIndependent K f) {i k : Fin r} (hik : i ≠ k) (c : K) :
    LinearIndependent K (Function.update f i (f i - c • f k)) := by
  have hc : (Pi.single i (-c) : Fin r → K) k = 0 := by
    simp [Ne.symm hik]
  have := (linearIndependent_add_smul_iff (v := f) hc).mpr hf
  have heq : Function.update f i (f i - c • f k) = f + fun x => (Pi.single i (-c) : Fin r → K) x • f k := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [sub_eq_add_neg]
    · simp [Pi.single_apply, hj]
  rw [heq]
  exact this

lemma wronskian_ne_zero_of_linIndep {K : Type} [Field K] [CharZero K] {r : ℕ} :
    ∀ (n : ℕ) (f : Fin r → K[X]), ∑ i, (f i).natDegree = n → LinearIndependent K f →
      BorderDiffEq.wronskian f ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf
  have hne : ∀ i, f i ≠ 0 := fun i => hf.ne_zero i
  by_cases hinj : Function.Injective fun i => (f i).natDegree
  · exact wronskian_ne_zero_of_injective f hne hinj
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, k, hdeg, hik⟩ := hinj
    set c : K := (f i).leadingCoeff / (f k).leadingCoeff with hc
    have hf' : LinearIndependent K (Function.update f i (f i - c • f k)) :=
      linIndep_update f hf hik c
    have hne' : f i - c • f k ≠ 0 := by
      have := hf'.ne_zero i
      simpa using this
    have hlck : (f k).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne k)
    have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr (hne i)) hlck
    have hdeg_i : (f i - c • f k).natDegree < (f i).natDegree := by
      apply natDegree_lt_natDegree hne'
      apply degree_sub_lt_left _ (hne i)
      · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hlck]
      · rw [smul_eq_C_mul, degree_C_mul hc0, degree_eq_natDegree (hne i),
          degree_eq_natDegree (hne k)]
        exact_mod_cast hdeg
    have hlt : ∑ j, (Function.update f i (f i - c • f k) j).natDegree < n := by
      rw [← hn]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact hdeg_i.le
        · rw [Function.update_of_ne hj]
      · exact ⟨i, Finset.mem_univ _, by simpa using hdeg_i⟩
    rw [← wronskian_update f hik c]
    exact ih _ hlt _ rfl hf'

end P2M_967a1922

theorem solution (K : Type) [Field K] [CharZero K] (r : ℕ) (f : Fin r → Polynomial K) :
    wronskian f = 0 ↔ ¬ LinearIndependent K f := by
  constructor
  · intro h hf
    exact P2M_967a1922.wronskian_ne_zero_of_linIndep _ f rfl hf h
  · intro h
    rw [Fintype.not_linearIndependent_iff] at h
    obtain ⟨g, hg, i, hi⟩ := h
    unfold BorderDiffEq.wronskian
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun a => Polynomial.C (g a), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp only [Pi.zero_apply, Polynomial.C_eq_zero] at this
      exact hi this
    · funext j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have : ∑ a, Polynomial.C (g a) * Polynomial.derivative^[(j : ℕ)] (f a) =
          Polynomial.derivative^[(j : ℕ)] (∑ a, g a • f a) := by
        rw [Polynomial.iterate_derivative_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul]
      rw [this, hg, Polynomial.iterate_derivative_zero]
