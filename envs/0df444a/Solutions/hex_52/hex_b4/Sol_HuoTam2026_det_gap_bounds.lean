-- Prove2me | solution 1 for HuoTam2026.det_gap_bounds
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:32:30.465919+00:00
-- url     : https://prove2.me/submissions/4e548e8e-2d18-4816-a7fb-d9e349fd071f

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

open HuoTam2026
open Matrix
open scoped ComplexOrder

private lemma finm_nonempty {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) : Nonempty (Fin m) := by
  have h1 : (0 : ℝ) < ∑ i : Fin m, w i := by rw [h.sum_one]; norm_num
  have h2 : 0 < m := by
    by_contra hm
    push Not at hm
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this
    simp at h1
  exact ⟨⟨0, h2⟩⟩

private lemma one_sub_wSecond_posDef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (1 - wSecond w Z).PosDef := by
  have hsum : (1 - wSecond w Z) = ∑ i : Fin m, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
    have h1 : (∑ i : Fin m, (w i : ℂ) • (1 : Matrix n n ℂ)) = 1 := by
      simp only [← Finset.sum_smul]
      have hsum1 : (∑ i : Fin m, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
      rw [hsum1, one_smul]
    rw [show (∑ i : Fin m, (w i : ℂ) • (1 - (Z i)ᴴ * Z i)) =
        (∑ i : Fin m, (w i : ℂ) • (1 : Matrix n n ℂ)) - wSecond w Z from by
      simp only [wSecond, smul_sub, Finset.sum_sub_distrib], h1]
  rw [hsum]
  have _ : Nonempty (Fin m) := finm_nonempty w Z h
  exact Matrix.posDef_sum Finset.univ_nonempty
    (fun i _ => (h.contr i).smul (by exact_mod_cast h.pos i))

private lemma variance_eq_sum {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i : Fin m, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  have hsum1 : (∑ i : Fin m, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
  simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub, smul_sub, Finset.sum_sub_distrib]
  have hL : (∑ i : Fin m, (w i : ℂ) • ((Z i)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    simp only [← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    simp only [wMean, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  have hR : (∑ i : Fin m, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * wMean w Z := by
    simp only [← Matrix.mul_smul, ← Matrix.mul_sum]
    rfl
  have hC : (∑ i : Fin m, (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [← Finset.sum_smul, hsum1, one_smul]
  rw [hL, hR, hC]
  unfold variance wSecond
  abel

private lemma variance_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (variance w Z).PosSemidef := by
  rw [variance_eq_sum w Z h]
  exact Matrix.posSemidef_sum Finset.univ
    (fun i _ => (Matrix.posSemidef_conjTranspose_mul_self (Z i - wMean w Z)).smul
      (by exact_mod_cast le_of_lt (h.pos i)))

private lemma one_sub_wMean_sq_posDef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (1 - (wMean w Z)ᴴ * wMean w Z).PosDef := by
  have : (1 - (wMean w Z)ᴴ * wMean w Z) = (1 - wSecond w Z) + variance w Z := by
    unfold variance wSecond
    abel
  rw [this]
  exact (one_sub_wSecond_posDef w Z h).add_posSemidef (variance_posSemidef w Z h)

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  have hAh := hA.isHermitian
  set U : Matrix n n ℂ := (hAh.eigenvectorUnitary : Matrix n n ℂ)
  have hA_spec : A = U * diagonal (fun k => (hAh.eigenvalues k : ℂ)) * star U :=
    hAh.spectral_theorem
  have hM : (star U * B * U).PosSemidef := by
    have hst : star U * B * U = star U * B * star (star U) := by simp
    rw [hst]
    exact ((Unitary.isUnit_coe (U := hAh.eigenvectorUnitary)).star.posSemidef_star_right_conjugate_iff).mpr hB
  have htr : trace (A * B) = trace (diagonal (fun k => (hAh.eigenvalues k : ℂ)) * (star U * B * U)) := by
    conv_lhs => rw [hA_spec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hk_ev : 0 ≤ hAh.eigenvalues k := hA.eigenvalues_nonneg k
  have hk_diag : 0 ≤ (star U * B * U) k k := by
    have hdp := hM.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdp
  have hk_diag_re : 0 ≤ ((star U * B * U) k k).re := (RCLike.nonneg_iff.mp hk_diag).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hk_ev hk_diag_re

private lemma trace_conj_diag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hUhU : star U * U = 1) (d : n → ℂ) :
    trace (U * diagonal d * star U) = ∑ k, d k := by
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma det_conj_diag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hUhU : star U * U = 1) (d : n → ℂ) :
    det (U * diagonal d * star U) = ∏ k, d k := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have h1 : U.det * (∏ k, d k) * (star U).det = (star U * U).det * ∏ k, d k := by
    rw [Matrix.det_mul]; ring
  rw [h1, hUhU, Matrix.det_one, one_mul]

private lemma isHermitian_conj_real_diag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) :
    (U * diagonal (fun k => (d k : ℂ)) * star U).IsHermitian := by
  rw [Matrix.IsHermitian]
  change (U * diagonal (fun k => (d k : ℂ)) * star U)ᴴ = U * diagonal (fun k => (d k : ℂ)) * star U
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hdiag : (diagonal (fun k => (d k : ℂ)))ᴴ = diagonal (fun k => (d k : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hs1 : (star U)ᴴ = U := conjTranspose_conjTranspose U
  have hs2 : Uᴴ = star U := rfl
  rw [hs1, hs2, hdiag, Matrix.mul_assoc]

private lemma one_sub_diagonal {n : Type*} [DecidableEq n] (d : n → ℂ) :
    (1 : Matrix n n ℂ) - diagonal d = diagonal (fun k => 1 - d k) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma diagonal_sub_one {n : Type*} [DecidableEq n] (d : n → ℂ) :
    diagonal d - (1 : Matrix n n ℂ) = diagonal (fun k => d k - 1) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma det_gap_of_Q {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ_psd : Q.PosSemidef) (h1Q_pd : (1 - Q).PosDef) :
    (trace Q).re ≤ -Real.log (det (1 - Q)).re ∧
      (Q ≠ 0 → (trace Q).re < -Real.log (det (1 - Q)).re) := by
  have hQh := hQ_psd.isHermitian
  let UQ : Matrix n n ℂ := (hQh.eigenvectorUnitary : Matrix n n ℂ)
  have hUQ_UhU : star UQ * UQ = 1 := Unitary.coe_star_mul_self _
  have hUQ_UUh : UQ * star UQ = 1 := Unitary.coe_mul_star_self _
  have hUQ_unit : IsUnit UQ := Unitary.isUnit_coe
  let μ : n → ℝ := hQh.eigenvalues
  have hQ_spec : Q = UQ * diagonal (fun k => (μ k : ℂ)) * star UQ :=
    hQh.spectral_theorem
  have h1Q_spec : 1 - Q = UQ * diagonal (fun k => ((1 - μ k : ℝ) : ℂ)) * star UQ := by
    calc 1 - Q
        = UQ * (1 : Matrix n n ℂ) * star UQ - Q := by rw [Matrix.mul_one, hUQ_UUh]
      _ = UQ * (1 : Matrix n n ℂ) * star UQ -
            UQ * diagonal (fun k => (μ k : ℂ)) * star UQ := by conv_lhs => rw [hQ_spec]
      _ = UQ * (1 - diagonal (fun k => (μ k : ℂ))) * star UQ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = UQ * diagonal (fun k => ((1 - μ k : ℝ) : ℂ)) * star UQ := by
          rw [one_sub_diagonal]; push_cast; rfl
  have hμ_lt_one : ∀ k, μ k < 1 := by
    have hpd := h1Q_pd
    rw [h1Q_spec, hUQ_unit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff] at hpd
    intro k
    have hk : 0 < 1 - μ k := by simpa using (RCLike.pos_iff.mp (hpd k)).1
    linarith
  have htrQ : (trace Q).re = ∑ k, μ k := by
    conv_lhs => rw [hQ_spec]
    rw [trace_conj_diag UQ hUQ_UhU, Complex.re_sum]
    simp [μ]
  have hdet1Q : (det (1 - Q)).re = ∏ k, (1 - μ k) := by
    rw [h1Q_spec, det_conj_diag UQ hUQ_UhU]
    have hprod : (∏ k : n, ((1 - μ k : ℝ) : ℂ)) = ((∏ k : n, (1 - μ k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  have hlog_eq : -Real.log (det (1 - Q)).re = ∑ k, -Real.log (1 - μ k) := by
    rw [hdet1Q, Real.log_prod (fun k _ => ne_of_gt (sub_pos.mpr (hμ_lt_one k))),
      ← Finset.sum_neg_distrib]
  have hpointwise : ∀ k, μ k ≤ -Real.log (1 - μ k) := by
    intro k
    have h1m : 0 < 1 - μ k := sub_pos.mpr (hμ_lt_one k)
    have hexp := Real.add_one_le_exp (-μ k)
    have hlog := Real.log_le_log h1m (by linarith : 1 - μ k ≤ Real.exp (-μ k))
    rw [Real.log_exp] at hlog
    linarith
  refine ⟨?_, ?_⟩
  · rw [htrQ, hlog_eq]
    exact Finset.sum_le_sum (fun k _ => hpointwise k)
  · intro hQne
    have hexk : ∃ k : n, μ k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hQne
      rw [hQ_spec]
      have hdiag : diagonal (fun k => (μ k : ℂ)) = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij, hall]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨k0, hk0⟩ := hexk
    have hstrict : μ k0 < -Real.log (1 - μ k0) := by
      have h1m : 0 < 1 - μ k0 := sub_pos.mpr (hμ_lt_one k0)
      have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hk0)
      have hlog := Real.log_lt_log h1m (by linarith : 1 - μ k0 < Real.exp (-μ k0))
      rw [Real.log_exp] at hlog
      linarith
    rw [htrQ, hlog_eq]
    exact Finset.sum_lt_sum (fun k _ => hpointwise k) ⟨k0, Finset.mem_univ k0, hstrict⟩

private lemma det_gap_core {n : Type*} [Fintype n] [DecidableEq n]
    {B V S : Matrix n n ℂ} (hB : B.PosDef) (hV : V.PosSemidef) (hS : S.PosDef)
    (hBV : B - V = S) (h1B : (1 - B).PosSemidef) :
    (trace (B⁻¹ * V)).re ≤ -Real.log (det (1 - B⁻¹ * V)).re ∧
      (trace V).re ≤ (trace (B⁻¹ * V)).re ∧
      (V ≠ 0 → (trace (B⁻¹ * V)).re < -Real.log (det (1 - B⁻¹ * V)).re) := by
  have hBh := hB.isHermitian
  let U : Matrix n n ℂ := (hBh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUunit : IsUnit U := Unitary.isUnit_coe
  have hB_spec : B = U * diagonal (fun k => (hBh.eigenvalues k : ℂ)) * star U :=
    hBh.spectral_theorem
  have hB_pos : ∀ k, 0 < hBh.eigenvalues k := hB.eigenvalues_pos
  have hB_le_one : ∀ k, hBh.eigenvalues k ≤ 1 := by
    have h1B_eq : 1 - B = U * diagonal (fun k => ((1 - hBh.eigenvalues k : ℝ) : ℂ)) * star U := by
      calc 1 - B
          = U * (1 : Matrix n n ℂ) * star U - B := by rw [Matrix.mul_one, hUUh]
        _ = U * (1 : Matrix n n ℂ) * star U -
              U * diagonal (fun k => (hBh.eigenvalues k : ℂ)) * star U := by conv_lhs => rw [hB_spec]
        _ = U * (1 - diagonal (fun k => (hBh.eigenvalues k : ℂ))) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * diagonal (fun k => ((1 - hBh.eigenvalues k : ℝ) : ℂ)) * star U := by
            rw [one_sub_diagonal]; push_cast; rfl
    have h1B' := h1B
    rw [h1B_eq, hUunit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff] at h1B'
    intro k
    have hk : 0 ≤ 1 - hBh.eigenvalues k := by simpa using (RCLike.nonneg_iff.mp (h1B' k)).1
    linarith
  let Dinv : n → ℂ := fun k => ((hBh.eigenvalues k)⁻¹ : ℂ)
  have hBinv : B⁻¹ = U * diagonal Dinv * star U := by
    have hmul : B * (U * diagonal Dinv * star U) = 1 := by
      calc B * (U * diagonal Dinv * star U)
          = (U * diagonal (fun k => (hBh.eigenvalues k : ℂ)) * star U) *
              (U * diagonal Dinv * star U) := by conv_lhs => rw [hB_spec]
        _ = U * diagonal (fun k => (hBh.eigenvalues k : ℂ)) * (star U * U) *
              diagonal Dinv * star U := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun k => (hBh.eigenvalues k : ℂ)) * diagonal Dinv) * star U := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (1 : Matrix n n ℂ) * star U := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; by_cases hij : i = j
            · subst hij
              simp only [Dinv, diagonal_apply_eq, Matrix.one_apply_eq]
              exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hB_pos i)))
            · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hUUh]
    exact Matrix.inv_eq_right_inv hmul
  have hBinv_sub_one : (B⁻¹ - 1).PosSemidef := by
    have heq : B⁻¹ - 1 = U * diagonal (fun k => (((hBh.eigenvalues k)⁻¹ - 1 : ℝ) : ℂ)) * star U := by
      calc B⁻¹ - 1
          = U * diagonal Dinv * star U - U * (1 : Matrix n n ℂ) * star U := by
            rw [hBinv, Matrix.mul_one, hUUh]
        _ = U * (diagonal Dinv - 1) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * diagonal (fun k => (((hBh.eigenvalues k)⁻¹ - 1 : ℝ) : ℂ)) * star U := by
            rw [diagonal_sub_one]; simp only [Dinv]; push_cast; rfl
    rw [heq, hUunit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
    intro k
    rw [RCLike.nonneg_iff]
    constructor
    · simpa [sub_nonneg] using (one_le_inv₀ (hB_pos k)).mpr (hB_le_one k)
    · simp
  have h_trV_le_E : (trace V).re ≤ (trace (B⁻¹ * V)).re := by
    have hdiff : (trace (B⁻¹ * V)).re - (trace V).re = (trace ((B⁻¹ - 1) * V)).re := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    have hnn := posSemidef_trace_mul_nonneg hBinv_sub_one hV
    linarith
  let Bhalf : Matrix n n ℂ := U * diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ)) * star U
  let Bnhalf : Matrix n n ℂ := U * diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) * star U
  have hBnhalf_herm : Bnhalf.IsHermitian :=
    isHermitian_conj_real_diag U (fun k => (Real.sqrt (hBh.eigenvalues k))⁻¹)
  have hBnhalf_sq : Bnhalf * Bnhalf = B⁻¹ := by
    calc Bnhalf * Bnhalf
        = U * diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) * (star U * U) *
            diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) * star U := by
          simp only [Bnhalf, Matrix.mul_assoc]
      _ = U * (diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) *
            diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ))) * star U := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B⁻¹ := by
          rw [hBinv, Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; ext k
          simp only [Dinv]
          norm_cast
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hB_pos k))]
  have hBnhalf_Bhalf : Bnhalf * Bhalf = 1 := by
    calc Bnhalf * Bhalf
        = U * diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) * (star U * U) *
            diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ)) * star U := by
          simp only [Bnhalf, Bhalf, Matrix.mul_assoc]
      _ = U * (diagonal (fun k => (((Real.sqrt (hBh.eigenvalues k))⁻¹ : ℝ) : ℂ)) *
            diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ))) * star U := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix n n ℂ) * star U := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, Matrix.one_apply_eq]
            push_cast
            exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hB_pos i))))
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  have hBhalf_Bnhalf : Bhalf * Bnhalf = 1 := mul_eq_one_comm.mp hBnhalf_Bhalf
  have hBnhalf_unit : IsUnit Bnhalf := ⟨⟨Bnhalf, Bhalf, hBnhalf_Bhalf, hBhalf_Bnhalf⟩, rfl⟩
  have hBhalf_sq : Bhalf * Bhalf = B := by
    calc Bhalf * Bhalf
        = U * diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ)) * (star U * U) *
            diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ)) * star U := by
          simp only [Bhalf, Matrix.mul_assoc]
      _ = U * (diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ)) *
            diagonal (fun k => (Real.sqrt (hBh.eigenvalues k) : ℂ))) * star U := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun k => (hBh.eigenvalues k : ℂ)) * star U := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext k
          norm_cast
          exact Real.mul_self_sqrt (le_of_lt (hB_pos k))
      _ = B := hB_spec.symm
  let Q : Matrix n n ℂ := Bnhalf * V * Bnhalf
  have hQ_psd : Q.PosSemidef := by
    have h1 : Q = Bnhalf * V * Bnhalfᴴ := by
      show Bnhalf * V * Bnhalf = Bnhalf * V * Bnhalfᴴ
      rw [hBnhalf_herm.eq]
    rw [h1]
    exact hV.mul_mul_conjTranspose_same Bnhalf
  have h1Q_eq : 1 - Q = Bnhalf * S * star Bnhalf := by
    have hst : star Bnhalf = Bnhalf := hBnhalf_herm.eq
    rw [hst]
    calc 1 - Q
        = Bnhalf * B * Bnhalf - Bnhalf * V * Bnhalf := by
          congr 1
          calc (1 : Matrix n n ℂ)
              = (Bnhalf * Bhalf) * (Bhalf * Bnhalf) := by rw [hBnhalf_Bhalf, hBhalf_Bnhalf, Matrix.one_mul]
            _ = Bnhalf * (Bhalf * Bhalf) * Bnhalf := by simp only [Matrix.mul_assoc]
            _ = Bnhalf * B * Bnhalf := by rw [hBhalf_sq]
      _ = (Bnhalf * B - Bnhalf * V) * Bnhalf := by rw [← Matrix.sub_mul]
      _ = Bnhalf * (B - V) * Bnhalf := by rw [← Matrix.mul_sub]
      _ = Bnhalf * S * Bnhalf := by rw [hBV]
  have h1Q_pd : (1 - Q).PosDef := by
    rw [h1Q_eq]
    exact (hBnhalf_unit.posDef_star_right_conjugate_iff).mpr hS
  have hE_eq : trace (B⁻¹ * V) = trace Q := by
    rw [← hBnhalf_sq, Matrix.mul_assoc, Matrix.trace_mul_comm Bnhalf (Bnhalf * V)]
  have hdet_eq : det (1 - B⁻¹ * V) = det (1 - Q) := by
    have hsim : Bnhalf * (1 - Q) * Bhalf = 1 - B⁻¹ * V := by
      calc Bnhalf * (1 - Q) * Bhalf
          = Bnhalf * Bhalf - Bnhalf * Q * Bhalf := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        _ = 1 - Bnhalf * (Bnhalf * V * Bnhalf) * Bhalf := by rw [hBnhalf_Bhalf]
        _ = 1 - (Bnhalf * Bnhalf) * V * (Bnhalf * Bhalf) := by simp only [Matrix.mul_assoc]
        _ = 1 - B⁻¹ * V := by rw [hBnhalf_sq, hBnhalf_Bhalf, Matrix.mul_one]
    rw [← hsim]
    calc det (Bnhalf * (1 - Q) * Bhalf)
        = det (Bnhalf * (1 - Q)) * Bhalf.det := Matrix.det_mul _ _
      _ = Bnhalf.det * (1 - Q).det * Bhalf.det := by rw [Matrix.det_mul]
      _ = (Bnhalf.det * Bhalf.det) * (1 - Q).det := by ring
      _ = (Bnhalf * Bhalf).det * (1 - Q).det := by rw [← Matrix.det_mul]
      _ = (1 - Q).det := by rw [hBnhalf_Bhalf, Matrix.det_one, one_mul]
  obtain ⟨hQ1, hQ2⟩ := det_gap_of_Q hQ_psd h1Q_pd
  refine ⟨?_, h_trV_le_E, ?_⟩
  · rw [hE_eq, hdet_eq]; exact hQ1
  · intro hVne
    rw [hE_eq, hdet_eq]
    apply hQ2
    intro hQ0
    apply hVne
    calc V = (Bhalf * Bnhalf) * V * (Bnhalf * Bhalf) := by
          rw [hBhalf_Bnhalf, hBnhalf_Bhalf, Matrix.one_mul, Matrix.mul_one]
      _ = Bhalf * Q * Bhalf := by simp only [Q, Matrix.mul_assoc]
      _ = 0 := by rw [hQ0, Matrix.mul_zero, Matrix.zero_mul]

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    termE w Z ≤ detGap w Z ∧ (trace (variance w Z)).re ≤ termE w Z ∧
      (variance w Z ≠ 0 → termE w Z < detGap w Z) := by
  have hB : (1 - (wMean w Z)ᴴ * wMean w Z).PosDef := one_sub_wMean_sq_posDef w Z h
  have hV : (variance w Z).PosSemidef := variance_posSemidef w Z h
  have hS : (1 - wSecond w Z).PosDef := one_sub_wSecond_posDef w Z h
  have hBV : (1 - (wMean w Z)ᴴ * wMean w Z) - variance w Z = 1 - wSecond w Z := by
    unfold variance wSecond; abel
  have h1B : (1 - (1 - (wMean w Z)ᴴ * wMean w Z)).PosSemidef := by
    have : 1 - (1 - (wMean w Z)ᴴ * wMean w Z) = (wMean w Z)ᴴ * wMean w Z := by abel
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  simpa only [termE, detGap, detIQ, qSim] using det_gap_core hB hV hS hBV h1B
