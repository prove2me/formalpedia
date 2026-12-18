-- Prove2me | solution 1 for EntAssistOneWay.Separation.fact_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:18:06.850336+00:00
-- url     : https://prove2.me/submissions/ff28bae9-3583-49c8-ac70-e3242eb4af7a

import Definitions.hex_ba.hex_d6.Def_EntAssistOneWay_Separation_Analysis

open scoped BigOperators ComplexOrder
open Classical
set_option autoImplicit false

open EntAssistOneWay.Separation
noncomputable section

namespace F22

/-- Pairing inequality for one pair of exponents of equal parity. -/
lemma pair_le (x y : ℝ) (a b : ℕ) (hab : Even a ↔ Even b) :
    x ^ a * y ^ b + x ^ b * y ^ a ≤ x ^ (a + b) + y ^ (a + b) := by
  have key : 0 ≤ (x ^ a - y ^ a) * (x ^ b - y ^ b) := by
    by_cases ha : Even a
    · have hb : Even b := hab.mp ha
      rw [← ha.pow_abs x, ← ha.pow_abs y, ← hb.pow_abs x, ← hb.pow_abs y]
      rcases le_total |x| |y| with h | h
      · apply mul_nonneg_of_nonpos_of_nonpos
        · exact sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h a)
        · exact sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h b)
      · apply mul_nonneg
        · exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h a)
        · exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h b)
    · have hb : ¬ Even b := fun h => ha (hab.mpr h)
      rw [Nat.not_even_iff_odd] at ha hb
      rcases le_total x y with h | h
      · apply mul_nonneg_of_nonpos_of_nonpos
        · exact sub_nonpos.mpr (ha.pow_le_pow.mpr h)
        · exact sub_nonpos.mpr (hb.pow_le_pow.mpr h)
      · apply mul_nonneg
        · exact sub_nonneg.mpr (ha.pow_le_pow.mpr h)
        · exact sub_nonneg.mpr (hb.pow_le_pow.mpr h)
  have e : (x ^ a - y ^ a) * (x ^ b - y ^ b) =
      x ^ (a + b) + y ^ (a + b) - (x ^ a * y ^ b + x ^ b * y ^ a) := by ring
  linarith

/-- `Σ_{j=0}^m x^j y^{m-j} ≤ (m+1)/2 (x^m + y^m)` for even `m`. -/
lemma geom_le (x y : ℝ) (m : ℕ) (hm : Even m) :
    ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) ≤ ((m : ℝ) + 1) / 2 * (x ^ m + y ^ m) := by
  have hrefl : ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) =
      ∑ j ∈ Finset.range (m + 1), x ^ (m - j) * y ^ j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
  have h2 : 2 * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) ≤
      ∑ _j ∈ Finset.range (m + 1), (x ^ m + y ^ m) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hrefl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hpar : Even j ↔ Even (m - j) := by
      rw [Nat.even_sub (by omega)]; tauto
    have := pair_le x y j (m - j) hpar
    rw [show j + (m - j) = m by omega] at this
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

variable {d : ℕ}

lemma conj_pow (U M : Matrix (Fin d) (Fin d) ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (j : ℕ) : (U * M * star U) ^ j = U * M ^ j * star U := by
  induction j with
  | zero => simp [hU']
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]

lemma trace_formula (A P Q : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (j l : ℕ) :
    (A * P ^ j * A * Q ^ l).trace.re =
      ∑ a, ∑ b, Complex.normSq ((star (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * A *
        (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) b a) *
          (hP.eigenvalues a ^ j * hQ.eigenvalues b ^ l) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUdef
  set V : Matrix (Fin d) (Fin d) ℂ := (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hVdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hPd : P = U * Matrix.diagonal (fun a => (hP.eigenvalues a : ℂ)) * star U := by
    conv_lhs => rw [hP.spectral_theorem]
    rfl
  have hQd : Q = V * Matrix.diagonal (fun b => (hQ.eigenvalues b : ℂ)) * star V := by
    conv_lhs => rw [hQ.spectral_theorem]
    rfl
  have hPj : P ^ j = U * Matrix.diagonal (fun a => (hP.eigenvalues a : ℂ) ^ j) * star U := by
    have h1 := congrArg (· ^ j) hPd
    rw [h1, conj_pow U _ hU hU', Matrix.diagonal_pow]; rfl
  have hQl : Q ^ l = V * Matrix.diagonal (fun b => (hQ.eigenvalues b : ℂ) ^ l) * star V := by
    have h1 := congrArg (· ^ l) hQd
    rw [h1, conj_pow V _ hV hV', Matrix.diagonal_pow]; rfl
  set B := star V * A * U with hB
  have hBs : star B = star U * A * V := by
    rw [hB, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose A, hA.eq,
      Matrix.mul_assoc]
  have htr : (A * P ^ j * A * Q ^ l).trace =
      (B * Matrix.diagonal (fun a => (hP.eigenvalues a : ℂ) ^ j) * star B *
        Matrix.diagonal (fun b => (hQ.eigenvalues b : ℂ) ^ l)).trace := by
    rw [hPj, hQl, hBs, hB]
    rw [show A * (U * Matrix.diagonal (fun a => (hP.eigenvalues a : ℂ) ^ j) * star U) * A *
        (V * Matrix.diagonal (fun b => (hQ.eigenvalues b : ℂ) ^ l) * star V) =
        (A * U * Matrix.diagonal (fun a => (hP.eigenvalues a : ℂ) ^ j) * star U * A * V *
          Matrix.diagonal (fun b => (hQ.eigenvalues b : ℂ) ^ l)) * star V by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_apply]
  rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : B a x * star (B a x) = (Complex.normSq (B a x) : ℂ) := Complex.mul_conj (B a x)
  have e : B a x * (hP.eigenvalues x : ℂ) ^ j * star (B a x) * (hQ.eigenvalues a : ℂ) ^ l =
      (B a x * star (B a x)) * (((hP.eigenvalues x ^ j * hQ.eigenvalues a ^ l : ℝ)) : ℂ) := by
    push_cast; ring
  rw [e, hc, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma sum_le (A P Q : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (m : ℕ) (hm : Even m) :
    (∑ j ∈ Finset.range (m + 1), (A * P ^ j * A * Q ^ (m - j)).trace).re ≤
      ((m : ℝ) + 1) / 2 * ((A * A * P ^ m).trace.re + (A * A * Q ^ m).trace.re) := by
  have h1 : (A * A * P ^ m).trace = (A * P ^ m * A * Q ^ 0).trace := by
    rw [pow_zero, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm A]
  have h2 : (A * A * Q ^ m).trace = (A * P ^ 0 * A * Q ^ m).trace := by
    rw [pow_zero, Matrix.mul_one]
  rw [h1, h2, Complex.re_sum, trace_formula A P Q hA hP hQ, trace_formula A P Q hA hP hQ]
  simp_rw [trace_formula A P Q hA hP hQ]
  set c : Fin d → Fin d → ℝ := fun a b => Complex.normSq ((star (hQ.eigenvectorUnitary :
    Matrix (Fin d) (Fin d) ℂ) * A * (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) b a)
    with hc
  have hc0 : ∀ a b, 0 ≤ c a b := fun a b => Complex.normSq_nonneg _
  rw [Finset.sum_comm]
  calc ∑ a, ∑ j ∈ Finset.range (m + 1), ∑ b, c a b *
        (hP.eigenvalues a ^ j * hQ.eigenvalues b ^ (m - j))
      = ∑ a, ∑ b, c a b * ∑ j ∈ Finset.range (m + 1),
          hP.eigenvalues a ^ j * hQ.eigenvalues b ^ (m - j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a, ∑ b, c a b * (((m : ℝ) + 1) / 2 *
          (hP.eigenvalues a ^ m + hQ.eigenvalues b ^ m)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (geom_le _ _ m hm) (hc0 a b)
    _ = ((m : ℝ) + 1) / 2 * (∑ a, ∑ b, c a b * (hP.eigenvalues a ^ m * hQ.eigenvalues b ^ 0) +
          ∑ a, ∑ b, c a b * (hP.eigenvalues a ^ 0 * hQ.eigenvalues b ^ m)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

open Matrix in
lemma quad_le (S : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ spectralNorm S * ∑ i, ‖w i‖ ^ 2 := by
  set v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w with hv
  have h1 : star w ⬝ᵥ (S *ᵥ w) = inner ℂ v (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S v) := by
    rw [hv, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : ‖v‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  rw [h1, ← h2]
  have hS : spectralNorm S = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S‖ := rfl
  rw [hS]
  calc (inner ℂ v (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S v)).re
      ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S‖ * ‖v‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) S‖ * ‖v‖ ^ 2 := by ring

open Matrix in
lemma trace_bound (S W : Matrix (Fin d) (Fin d) ℂ) :
    (S * (W * Wᴴ)).trace.re ≤ spectralNorm S * (W * Wᴴ).trace.re := by
  have e1 : (S * (W * Wᴴ)).trace = ∑ b, star (fun i => W i b) ⬝ᵥ (S *ᵥ (fun i => W i b)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
  have e2 : (W * Wᴴ).trace.re = ∑ b, ∑ i, ‖W i b‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
  rw [e1, e2, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => quad_le S _

/-! ### Rademacher averaging -/

variable {n : ℕ}

/-- Flip the `i`-th sign. -/
def flipE (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun c := Function.update c i (!c i)
  invFun c := Function.update c i (!c i)
  left_inv c := by
    funext l
    by_cases h : l = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv c := by
    funext l
    by_cases h : l = i
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma upd_pair {β : Type*} [AddCommMonoid β] (i : Fin n) (h : (Fin n → Bool) → β)
    (c : Fin n → Bool) :
    h (Function.update c i true) + h (Function.update c i false) = h c + h (flipE i c) := by
  show _ = h c + h (Function.update c i (!c i))
  cases hc : c i
  · rw [show Function.update c i false = c by rw [← hc]; exact Function.update_eq_self i c]
    simp only [Bool.not_false]
    rw [add_comm]
  · rw [show Function.update c i true = c by rw [← hc]; exact Function.update_eq_self i c]
    simp only [Bool.not_true]

lemma avg_upd {β : Type*} [AddCommMonoid β] (i : Fin n) (h : (Fin n → Bool) → β) :
    ∑ c, (h (Function.update c i true) + h (Function.update c i false)) = 2 • ∑ c, h c := by
  simp_rw [upd_pair i h]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (flipE i) h, two_nsmul]

noncomputable def eps (c : Fin n → Bool) (i : Fin n) : ℂ := if c i then 1 else -1

lemma eps_pair (i : Fin n) (g : (Fin n → Bool) → ℂ) (c : Fin n → Bool) :
    eps c i * g c + eps (flipE i c) i * g (flipE i c) =
      g (Function.update c i true) - g (Function.update c i false) := by
  show _ = g (Function.update c i true) - g (Function.update c i false)
  have hf : flipE i c = Function.update c i (!c i) := rfl
  rw [hf]
  unfold eps
  cases hc : c i
  · rw [show Function.update c i false = c by rw [← hc]; exact Function.update_eq_self i c]
    simp
    ring
  · rw [show Function.update c i true = c by rw [← hc]; exact Function.update_eq_self i c]
    simp
    ring

lemma sum_eps (i : Fin n) (g : (Fin n → Bool) → ℂ) :
    2 * ∑ c, eps c i * g c = ∑ c, (g (Function.update c i true) - g (Function.update c i false)) := by
  simp_rw [← eps_pair i g]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (flipE i) (fun c => eps c i * g c), two_mul]

/-- The Rademacher sum. -/
noncomputable def Xs (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (c : Fin n → Bool) :
    Matrix (Fin d) (Fin d) ℂ := ∑ i, eps c i • A i

lemma Xs_herm (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (c : Fin n → Bool) : (Xs A c).IsHermitian := by
  unfold Matrix.IsHermitian Xs
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, (hA i).eq]
  congr 1
  unfold eps
  split_ifs <;> simp

lemma Xs_diff (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (c : Fin n → Bool) (i : Fin n) :
    Xs A (Function.update c i true) - Xs A (Function.update c i false) = (2 : ℂ) • A i := by
  unfold Xs
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [eps, Function.update_self, if_true, Bool.false_eq_true, if_false]
    rw [← sub_smul]; norm_num
  · intro l _ hl
    simp only [eps, Function.update_of_ne hl, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma telescope (P Q : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    P ^ (m + 1) - Q ^ (m + 1) = ∑ j ∈ Finset.range (m + 1), P ^ j * (P - Q) * Q ^ (m - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one]
    have hs : ∑ j ∈ Finset.range (m + 1), P ^ j * (P - Q) * Q ^ (m + 1 - j) =
        (∑ j ∈ Finset.range (m + 1), P ^ j * (P - Q) * Q ^ (m - j)) * Q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [hs, ← ih]
    rw [pow_succ P (m + 1), pow_succ Q (m + 1)]
    noncomm_ring

lemma trace_succ (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (c : Fin n → Bool) (m : ℕ) :
    ((Xs A c) ^ (m + 2)).trace = ∑ i, eps c i * (A i * (Xs A c) ^ (m + 1)).trace := by
  rw [pow_succ' (Xs A c) (m + 1)]
  unfold Xs
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

lemma diff_trace (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (c : Fin n → Bool) (i : Fin n) (m : ℕ) :
    (A i * (Xs A (Function.update c i true)) ^ (m + 1)).trace -
        (A i * (Xs A (Function.update c i false)) ^ (m + 1)).trace =
      2 * ∑ j ∈ Finset.range (m + 1), (A i * (Xs A (Function.update c i true)) ^ j * A i *
        (Xs A (Function.update c i false)) ^ (m - j)).trace := by
  rw [← Matrix.trace_sub, ← Matrix.mul_sub, telescope, Xs_diff, Finset.mul_sum,
    Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.mul_assoc]

open Matrix in
lemma step (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ i, (A i).IsHermitian) (k : ℕ) :
    ∑ c, ((Xs A c) ^ (2 * k + 2)).trace.re ≤
      (2 * (k : ℝ) + 1) * spectralNorm (∑ i, A i ^ 2) * ∑ c, ((Xs A c) ^ (2 * k)).trace.re := by
  set m := 2 * k with hm
  have hmE : Even m := ⟨k, by omega⟩
  -- (1)-(5)
  have h5 : ∑ c, ((Xs A c) ^ (m + 2)).trace = ∑ i, ∑ c, ∑ j ∈ Finset.range (m + 1),
      (A i * (Xs A (Function.update c i true)) ^ j * A i *
        (Xs A (Function.update c i false)) ^ (m - j)).trace := by
    simp_rw [trace_succ A _ m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := sum_eps i (fun c => (A i * (Xs A c) ^ (m + 1)).trace)
    simp only at h3
    simp_rw [diff_trace A _ i m] at h3
    rw [← Finset.mul_sum] at h3
    exact mul_left_cancel₀ two_ne_zero h3
  -- (6)
  have h6 : (∑ c, ((Xs A c) ^ (m + 2)).trace).re ≤ ∑ i, ∑ c, ((m : ℝ) + 1) / 2 *
      ((A i * A i * (Xs A (Function.update c i true)) ^ m).trace.re +
        (A i * A i * (Xs A (Function.update c i false)) ^ m).trace.re) := by
    rw [h5, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    exact sum_le (A i) _ _ (hA i) (Xs_herm A hA _) (Xs_herm A hA _) m hmE
  -- (7)-(8)
  have h8 : ∑ i, ∑ c, ((m : ℝ) + 1) / 2 *
      ((A i * A i * (Xs A (Function.update c i true)) ^ m).trace.re +
        (A i * A i * (Xs A (Function.update c i false)) ^ m).trace.re) =
      ((m : ℝ) + 1) * ∑ c, ((∑ i, A i ^ 2) * (Xs A c) ^ m).trace.re := by
    have e : ∀ i, ∑ c, ((m : ℝ) + 1) / 2 *
        ((A i * A i * (Xs A (Function.update c i true)) ^ m).trace.re +
          (A i * A i * (Xs A (Function.update c i false)) ^ m).trace.re) =
        ((m : ℝ) + 1) * ∑ c, (A i * A i * (Xs A c) ^ m).trace.re := by
      intro i
      rw [← Finset.mul_sum]
      have := avg_upd i (fun c => (A i * A i * (Xs A c) ^ m).trace.re)
      simp only at this
      rw [this, two_nsmul]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.re_sum, ← Matrix.trace_sum, Finset.sum_mul]
    simp_rw [pow_two]
  -- (9)
  have h9 : ∀ c, ((∑ i, A i ^ 2) * (Xs A c) ^ m).trace.re ≤
      spectralNorm (∑ i, A i ^ 2) * ((Xs A c) ^ m).trace.re := by
    intro c
    have hX := Xs_herm A hA c
    have hW : (Xs A c) ^ m = (Xs A c) ^ k * ((Xs A c) ^ k)ᴴ := by
      rw [Matrix.conjTranspose_pow, hX.eq, ← pow_add, hm, two_mul]
    rw [hW]
    exact trace_bound _ _
  have hm' : ((m : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  rw [← Complex.re_sum]
  refine h6.trans ?_
  rw [h8, hm', mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => h9 c

lemma sum_bound (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ i, (A i).IsHermitian) (k : ℕ) :
    ∑ c, ((Xs A c) ^ (2 * k)).trace.re ≤
      (Fintype.card (Fin n → Bool) : ℝ) * ((d : ℝ) * (∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) *
        spectralNorm (∑ i, A i ^ 2) ^ k) := by
  have hs : 0 ≤ spectralNorm (∑ i, A i ^ 2) := norm_nonneg _
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, Matrix.trace_one, Fintype.card_fin, Finset.range_zero,
      Finset.prod_empty, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  | succ k ih =>
    have h1 := step A hA k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    refine h1.trans ?_
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) * spectralNorm (∑ i, A i ^ 2) := by positivity
    calc (2 * (k : ℝ) + 1) * spectralNorm (∑ i, A i ^ 2) * ∑ c, ((Xs A c) ^ (2 * k)).trace.re
        ≤ (2 * (k : ℝ) + 1) * spectralNorm (∑ i, A i ^ 2) *
            ((Fintype.card (Fin n → Bool) : ℝ) * ((d : ℝ) * (∏ j ∈ Finset.range k,
              (2 * (j : ℝ) + 1)) * spectralNorm (∑ i, A i ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (Fintype.card (Fin n → Bool) : ℝ) * ((d : ℝ) * (∏ j ∈ Finset.range (k + 1),
            (2 * (j : ℝ) + 1)) * spectralNorm (∑ i, A i ^ 2) ^ (k + 1)) := by
          rw [Finset.prod_range_succ, pow_succ]
          ring

end F22

open F22 in
theorem solution (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (p : ℕ) (hp : Even p) (hp₂ : 2 ≤ p) :
    uniformAverage (fun c : Fin n → Bool =>
      ((∑ i, (if c i then (1 : ℂ) else -1) • A i) ^ p).trace.re) ≤
      (d : ℝ) * (∏ j ∈ Finset.range (p / 2), (2 * (j : ℝ) + 1)) *
        spectralNorm (∑ i, A i ^ 2) ^ (p / 2) := by
  obtain ⟨k, hk⟩ := hp
  have hp2 : p = 2 * k := by omega
  have hk2 : p / 2 = k := by omega
  rw [hk2, hp2]
  have hb := sum_bound A hA k
  have hcard : (0 : ℝ) < Fintype.card (Fin n → Bool) := by exact_mod_cast Fintype.card_pos
  unfold uniformAverage
  rw [smul_eq_mul]
  have e : (∑ c : Fin n → Bool, ((∑ i, (if c i then (1 : ℂ) else -1) • A i) ^ (2 * k)).trace.re) =
      ∑ c, ((Xs A c) ^ (2 * k)).trace.re := rfl
  rw [e, inv_mul_le_iff₀ hcard]
  exact hb
