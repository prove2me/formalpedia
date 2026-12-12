-- Prove2me | solution 1 for SmoothVDCP.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:03.489217+00:00
-- url     : https://prove2.me/submissions/bf412bdf-b0d3-4ef7-9d14-42aa360b4976

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

open fwdDiff in
lemma L36_binomCoeff_eq_fwdDiff {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (d : ℕ) : binomCoeff g d = (fwdDiff (1 : ZMod p))^[d] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift, binomCoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul (ZMod p)]
  simp

lemma L36_binomCoeff_zero {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) : binomCoeff g 0 = g 0 := by
  simp [binomCoeff]

open fwdDiff in
lemma L36_newton {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (hg : g 0 = 0) (x : ZMod p) :
    g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • binomCoeff g d := by
  have hp := (Fact.out : p.Prime).two_le
  have hx : x.val < p := ZMod.val_lt x
  have h := shift_eq_sum_fwdDiff_iter (1 : ZMod p) g x.val 0
  simp only [nsmul_eq_mul, mul_one, zero_add, ZMod.natCast_zmod_val] at h
  rw [h]
  have e1 : ∑ k ∈ Finset.range (x.val + 1), x.val.choose k • (fwdDiff (1 : ZMod p))^[k] g 0
      = ∑ k ∈ Finset.range p, binom x k • binomCoeff g k := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      simp [binom, Nat.choose_eq_zero_of_lt (by omega : x.val < k)]
    · intro k _
      rw [← L36_binomCoeff_eq_fwdDiff, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      rfl
  rw [e1]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    have : k = 0 := by omega
    subst this
    simp [L36_binomCoeff_zero, hg]
  · intro k _; rfl


open Polynomial in
lemma L36_fact_ne_zero {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) :
    ((j.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  omega

open Polynomial in
lemma L36_eval_B {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) (x : ZMod p) :
    (C ((j.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) j).eval x = binom x j := by
  rw [eval_mul, eval_C, binom]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ (L36_fact_ne_zero hj), one_mul]

open Polynomial in
lemma L36_natDegree_B {p : ℕ} [Fact p.Prime] (c : ZMod p) (j : ℕ) :
    (C c * descPochhammer (ZMod p) j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree (ZMod p) j).le

open Polynomial in
lemma L36_coeff_B {p : ℕ} [Fact p.Prime] (c : ZMod p) (j : ℕ) :
    (C c * descPochhammer (ZMod p) j).coeff j = c := by
  rw [coeff_C_mul]
  have := (monic_descPochhammer (ZMod p) j).coeff_natDegree
  rw [descPochhammer_natDegree] at this
  rw [this, mul_one]

open Polynomial in
lemma L36_coeff_comp_affine {R : Type*} [CommRing R] (P : R[X]) (d : ℕ) (hP : P.natDegree ≤ d)
    (z u : R) : (P.comp (C z + X * C u)).coeff d = P.coeff d * u ^ d := by
  have hL : (C z + X * C u).natDegree ≤ 1 := by compute_degree
  conv_lhs => rw [P.as_sum_range' (d + 1) (by omega)]
  rw [sum_comp, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [zero_add, monomial_comp, coeff_C_mul]
    congr 1
    have := coeff_pow_of_natDegree_le (m := d) hL
    rw [mul_one] at this
    rw [this]
    simp
  · intro k hk
    rw [monomial_comp, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := (C z + X * C u) ^ k), mul_zero]
    simp only [Finset.mem_range] at hk
    calc ((C z + X * C u) ^ k).natDegree ≤ k * (C z + X * C u).natDegree := natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left _ hL
      _ < d := by omega

open Polynomial in
lemma L36_fwdDiff_poly {R : Type*} [CommRing R] (P : R[X]) (d : ℕ) (hP : P.natDegree ≤ d)
    (x : R) : (fwdDiff 1)^[d] P.eval x = P.coeff d * (d.factorial : R) := by
  rcases hP.lt_or_eq with h | h
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h, coeff_eq_zero_of_natDegree_lt h]
    simp
  · subst h
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.natCast_apply]
    rfl

theorem solution (p : ℕ) [Fact p.Prime] (n d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (a : ℕ → (Fin n → ZMod p)) (z u : ZMod p) :
    let g : (ℕ → (Fin n → ZMod p)) → ZMod p → (Fin n → ZMod p) :=
      fun a x => ∑ j ∈ Finset.Icc 1 d, binom x j • a j
    let c : (ℕ → (Fin n → ZMod p)) → ℕ → (Fin n → ZMod p) :=
      fun a => binomCoeff (fun t => g a (z + t * u) - g a z)
    (∀ t : ZMod p, g a (z + t * u) - g a z = ∑ j ∈ Finset.Icc 1 d, binom t j • c a j) ∧
    c a d = u ^ d • a d ∧
    (∀ a' : ℕ → (Fin n → ZMod p), (∀ j, 2 ≤ j → j ≤ d → a' j = a j) →
        c a' 1 - u • a' 1 = c a 1 - u • a 1) := by
  intro g c
  have hp := (Fact.out : p.Prime).two_le
  have key : ∀ i : Fin n, ∃ Q : Polynomial (ZMod p), Q.natDegree ≤ d ∧
      (∀ t, Q.eval t = (g a (z + t * u) - g a z) i) ∧
      Q.coeff d * (d.factorial : ZMod p) = u ^ d * a d i := by
    intro i
    refine ⟨∑ j ∈ Finset.Icc 1 d, Polynomial.C (a j i) *
        ((Polynomial.C ((j.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) j).comp
          (Polynomial.C z + Polynomial.X * Polynomial.C u)) - Polynomial.C (g a z i), ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
      have h1 := L36_natDegree_B ((j.factorial : ZMod p)⁻¹) j
      have h2 : (Polynomial.C z + Polynomial.X * Polynomial.C u).natDegree ≤ 1 := by
        compute_degree
      calc _ ≤ j * 1 := Nat.mul_le_mul h1 h2
        _ ≤ d := by omega
    · intro t
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum, Pi.sub_apply]
      congr 1
      show _ = (∑ j ∈ Finset.Icc 1 d, binom (z + t * u) j • a j) i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        L36_eval_B (by omega : j < p)]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Pi.smul_apply, smul_eq_mul]
      ring
    · rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C,
        if_neg (by omega : d ≠ 0), sub_zero, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, L36_coeff_comp_affine _ _ (L36_natDegree_B _ _),
          L36_coeff_B]
        rw [show a d i * ((d.factorial : ZMod p)⁻¹ * u ^ d) * (d.factorial : ZMod p) =
          u ^ d * a d i * ((d.factorial : ZMod p)⁻¹ * d.factorial) by ring,
          inv_mul_cancel₀ (L36_fact_ne_zero hdp), mul_one]
      · intro j hj hjd
        simp only [Finset.mem_Icc] at hj
        rw [Polynomial.coeff_C_mul, L36_coeff_comp_affine _ _
          ((L36_natDegree_B _ _).trans hj.2), Polynomial.coeff_eq_zero_of_natDegree_lt
          ((L36_natDegree_B _ _).trans_lt (lt_of_le_of_ne hj.2 hjd))]
        simp
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hd1, le_rfl⟩) h
  have hc : ∀ j i, (c a j) i =
      (fwdDiff (1 : ZMod p))^[j] (fun t => (g a (z + t * u) - g a z) i) 0 := by
    intro j i
    show (binomCoeff (fun t => g a (z + t * u) - g a z) j) i = _
    rw [← L36_binomCoeff_eq_fwdDiff]
    simp [binomCoeff, Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [L36_newton (fun t => g a (z + t * u) - g a z) (by simp) t]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj hj'
      simp only [Finset.mem_Icc] at hj hj'
      have hz : c a j = 0 := by
        funext i
        rw [hc]
        obtain ⟨Q, hQd, hQe, -⟩ := key i
        rw [show (fun t => (g a (z + t * u) - g a z) i) = Q.eval from
          funext fun t => (hQe t).symm,
          Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]
        rfl
      show binom t j • c a j = 0
      rw [hz, smul_zero]
  · funext i
    rw [Pi.smul_apply, smul_eq_mul, hc]
    obtain ⟨Q, hQd, hQe, hQc⟩ := key i
    rw [show (fun t => (g a (z + t * u) - g a z) i) = Q.eval from
      funext fun t => (hQe t).symm, L36_fwdDiff_poly Q d hQd, hQc]
  · intro a' ha'
    have hc1 : ∀ b, c b 1 = g b (z + u) - g b z := by
      intro b
      show binomCoeff _ 1 = _
      simp [binomCoeff, Finset.sum_range_succ]
    have hD : ∀ x, g a' x = g a x + binom x 1 • (a' 1 - a 1) := by
      intro x
      show ∑ j ∈ Finset.Icc 1 d, binom x j • a' j = ∑ j ∈ Finset.Icc 1 d, binom x j • a j + _
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
      · rw [smul_sub]
      · intro j hj hj1
        simp only [Finset.mem_Icc] at hj
        rw [ha' j (by omega) hj.2, sub_self]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hd1⟩) h
    have hb1 : ∀ x : ZMod p, binom x 1 = x := by
      intro x; simp [binom]
    rw [hc1, hc1, hD, hD, hb1, hb1]
    simp only [add_smul, smul_sub]
    abel
