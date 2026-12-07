-- Prove2me | solution 1 for KelnerLinSolve.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:32:37.134399+00:00
-- url     : https://prove2.me/submissions/16eb48f2-bb5c-49db-935b-c1af1cb31e4c

import Mathlib
import Definitions.hex_32.hex_38.Def_KelnerLinSolve_RatCongr

open Matrix

theorem hadamard_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin n))‖ := by
  set f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j) with hf
  set e := (EuclideanSpace.basisFun (Fin n) ℝ)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis h f
  have hA : e.toBasis.toMatrix f = A := by
    ext i j; simp [Module.Basis.toMatrix_apply, f, e]
  have hdet : b.toBasis.det f = b.toBasis.det e * A.det := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, ← hA, ← det_mul,
      ← OrthonormalBasis.coe_toBasis e, Module.Basis.toMatrix_mul_toMatrix]
  have h1 : |b.toBasis.det e| = 1 := by
    rcases b.det_to_matrix_orthonormalBasis_real e with h | h <;> simp [h]
  have h2 := InnerProductSpace.gramSchmidtOrthonormalBasis_det h f
  rw [show |A.det| = |b.toBasis.det f| by rw [hdet, abs_mul, h1, one_mul], h2, Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  calc |inner ℝ (b j) (f j)| ≤ ‖b j‖ * ‖f j‖ := abs_real_inner_le_norm _ _
    _ = ‖f j‖ := by rw [b.orthonormal.1 j, one_mul]

theorem hadamard_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ∀ i j, |A i j| ≤ T) : |A.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) * T ^ n := by
  refine (hadamard_col A).trans ?_
  have hcol : ∀ j, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin n))‖ ≤ √n * T := by
    intro j
    rw [EuclideanSpace.norm_eq, show √n * T = √(n * T ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT]]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin n, T ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
      _ = n * T ^ 2 := by simp
  calc ∏ j, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin n))‖
      ≤ ∏ _j : Fin n, √n * T := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hcol j
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * T ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf

theorem int_det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ T) : (|A.det| : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) * T ^ n := by
  have := hadamard_bound (A.map (Int.cast : ℤ → ℝ)) T hT (fun i j => by simpa using hA i j)
  have hd : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := by
    exact ((Int.castRingHom ℝ).map_det A).symm
  rw [hd] at this
  exact_mod_cast this

theorem rat_bounds (x : ℚ) (N d : ℤ) (hd : d ≠ 0) (hx : x = (N : ℚ) / d) :
    (x.den : ℤ) ∣ d ∧ x.num.natAbs ≤ N.natAbs ∧ x.num * d = N * x.den := by
  have hx' : x = Rat.divInt N d := by rw [hx, Rat.divInt_eq_div]
  refine ⟨hx' ▸ Rat.den_dvd N d, ?_, ?_⟩
  · by_cases hN : N = 0
    · subst hN; simp [hx]
    · exact Int.natAbs_le_of_dvd_ne_zero (hx' ▸ Rat.num_dvd N hd) hN
  · have h1 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have h2 : (N : ℚ) = x * d := by rw [hx]; field_simp
    have : (x.num : ℚ) * d = N * x.den := by rw [h1, h2]; ring
    exact_mod_cast this

theorem rat_unique (Q H : ℕ) (v : ℤ) (hQ : 2 * H ^ 2 < Q) (r r' : ℚ)
    (hr : (Q : ℤ) ∣ r.num - v * r.den) (hr' : (Q : ℤ) ∣ r'.num - v * r'.den)
    (hn : |r.num| ≤ H) (hd : r.den ≤ H) (hn' : |r'.num| ≤ H) (hd' : r'.den ≤ H) : r = r' := by
  have hdiv : (Q : ℤ) ∣ r.num * r'.den - r'.num * r.den := by
    have : r.num * r'.den - r'.num * r.den
        = (r.num - v * r.den) * r'.den - (r'.num - v * r'.den) * r.den := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hr' _)
  have hbound : |r.num * r'.den - r'.num * r.den| < Q := by
    have h1 : |r.num * r'.den| ≤ (H : ℤ) * H := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hn (by exact_mod_cast hd') (Nat.cast_nonneg _) (by positivity)
    have h2 : |r'.num * r.den| ≤ (H : ℤ) * H := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hn' (by exact_mod_cast hd) (Nat.cast_nonneg _) (by positivity)
    have hQ' : (2 * (H : ℤ) ^ 2) < Q := by exact_mod_cast hQ
    calc |r.num * r'.den - r'.num * r.den| ≤ |r.num * r'.den| + |r'.num * r.den| := abs_sub _ _
      _ < Q := by nlinarith
  have h0 : r.num * r'.den - r'.num * r.den = 0 := Int.eq_zero_of_abs_lt_dvd hdiv hbound
  rw [← Rat.num_div_den r, ← Rat.num_div_den r', div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast sub_eq_zero.mp h0

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (R L H : ℕ) (T : ℝ)
    (v : Fin n → ℤ) (hM : M.det ≠ 0) (hR : 2 ≤ R) (hL : 1 ≤ L) (hgcd : Int.gcd (R : ℤ) M.det = 1)
    (hT : 1 ≤ T) (hMT : ∀ i j, |(M i j : ℝ)| ≤ T) (hbT : ∀ i, |(b i : ℝ)| ≤ T)
    (hH : (n : ℝ) ^ ((n : ℝ) / 2) * T ^ n ≤ H)
    (hv : ∀ i, ((R : ℤ) ^ L) ∣ (M *ᵥ v) i - b i) (h4 : 2 * H ^ 2 < R ^ L) :
    let xstar : Fin n → ℚ := (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (b i : ℚ)
    let P : (Fin n → ℚ) → Prop := fun y =>
      ∀ i, KelnerLinSolve.RatCongr (y i) (v i) (R ^ L) ∧ |(y i).num| ≤ H ∧ (y i).den ≤ H
    P xstar ∧ ∀ y : Fin n → ℚ, P y → y = xstar := by
  intro xstar P
  set d := M.det with hd_def
  set N : Fin n → ℤ := M.adjugate *ᵥ b with hN
  have hx : ∀ i, xstar i = (N i : ℚ) / d := by
    intro i
    have hdetA : (M.map (Int.cast : ℤ → ℚ)).det = d := ((Int.castRingHom ℚ).map_det M).symm
    have hadj : (M.map (Int.cast : ℤ → ℚ)).adjugate = M.adjugate.map Int.cast :=
      ((Int.castRingHom ℚ).map_adjugate M).symm
    have hmv : (M.adjugate.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (b i : ℚ)) i = (N i : ℚ) :=
      ((Int.castRingHom ℚ).map_mulVec M.adjugate b i).symm
    simp only [xstar]
    rw [inv_def, hdetA, hadj, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, hmv, smul_eq_mul,
      inv_mul_eq_div]
  have hNb : ∀ i, (|N i| : ℝ) ≤ H := by
    intro i
    have : N i = (M.updateCol i b).det := by
      rw [hN, ← cramer_eq_adjugate_mulVec, cramer_apply]
    rw [this]
    refine (int_det_bound _ T (by linarith) fun k j => ?_).trans hH
    by_cases hj : j = i
    · subst hj; simpa using hbT k
    · simpa [updateCol_ne hj] using hMT k j
  have hdb : (|d| : ℝ) ≤ H := (int_det_bound M T (by linarith) hMT).trans hH
  have hcop : IsCoprime ((R : ℤ) ^ L) d :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).pow_left
  have hcong : ∀ i, ((R : ℤ) ^ L) ∣ d * v i - N i := by
    intro i
    have : d * v i - N i = (M.adjugate *ᵥ (M *ᵥ v - b)) i := by
      rw [mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      simp [hN, hd_def]
    rw [this, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (by simpa using hv j) _
  have hPx : P xstar := by
    intro i
    obtain ⟨hden, hnum, hcross⟩ := rat_bounds (xstar i) (N i) d hM (hx i)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← Nat.isCoprime_iff_coprime]
      push_cast
      exact (hcop.of_isCoprime_of_dvd_right hden).symm
    · push_cast
      apply hcop.dvd_of_dvd_mul_left
      have : d * ((xstar i).num - v i * (xstar i).den)
          = -((d * v i - N i) * (xstar i).den) := by linear_combination hcross
      rw [this]; exact (dvd_mul_of_dvd_left (hcong i) _).neg_right
    · have h1 : |N i| ≤ (H : ℤ) := by exact_mod_cast hNb i
      rw [← Int.natCast_natAbs] at h1 ⊢
      exact le_trans (by exact_mod_cast hnum) h1
    · have h1 : (xstar i).den ≤ d.natAbs := by
        have := Int.natAbs_le_of_dvd_ne_zero hden hM
        simpa using this
      have h2 : |d| ≤ (H : ℤ) := by exact_mod_cast hdb
      rw [← Int.natCast_natAbs] at h2
      exact h1.trans (by exact_mod_cast h2)
  refine ⟨hPx, fun y hy => funext fun i => ?_⟩
  obtain ⟨⟨_, hy1⟩, hy2, hy3⟩ := hy i
  obtain ⟨⟨_, hx1⟩, hx2, hx3⟩ := hPx i
  exact rat_unique (R ^ L) H (v i) h4 _ _ hy1 hx1 hy2 hy3 hx2 hx3
