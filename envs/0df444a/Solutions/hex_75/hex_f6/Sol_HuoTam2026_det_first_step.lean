-- Prove2me | solution 1 for HuoTam2026.det_first_step
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:29:14.376498+00:00
-- url     : https://prove2.me/submissions/e393bcfd-bd43-4d0e-b8ab-20157982531c

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

open Matrix
open scoped ComplexOrder
open HuoTam2026

private lemma variance_eq_sum {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by
    have : (∑ i, (w i : ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, h.sum_one, Complex.ofReal_one]
  have hWadj : (wMean w Z)ᴴ = ∑ i, (w i : ℂ) • (Z i)ᴴ := by
    simp only [wMean, conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have h1 : (∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z))) =
      ∑ i, ((w i : ℂ) • ((Z i)ᴴ * Z i) - (w i : ℂ) • ((Z i)ᴴ * wMean w Z) -
        (w i : ℂ) • ((wMean w Z)ᴴ * Z i) + (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, smul_sub, smul_sub, smul_sub]
    abel
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have t1 : (∑ i, (w i : ℂ) • ((Z i)ᴴ * Z i)) = wSecond w Z := rfl
  have t2 : (∑ i, (w i : ℂ) • ((Z i)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [hWadj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
  have t3 : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * wMean w Z := by
    have : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * ∑ i, (w i : ℂ) • Z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
    rw [this]; rfl
  have t4 : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [← Finset.sum_smul, hsumC, one_smul]
  rw [t1, t2, t3, t4, variance]
  abel

private lemma one_sub_wSecond_eq {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    1 - wSecond w Z = ∑ i, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by
    have : (∑ i, (w i : ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, h.sum_one, Complex.ofReal_one]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
  rfl

private lemma unitary_conj_det {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    det ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) = det M := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul]
  have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  rw [hU, det_one, one_mul]

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
  calc ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * X * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          Y * star (U : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = (U : Matrix n n ℂ) * X * 1 * Y * star (U : Matrix n n ℂ) := by
        rw [Unitary.coe_star_mul_self]
    _ = (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
        simp only [mul_one, mul_assoc]

private lemma one_le_prod_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_eq_one_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) (hprod : ∏ i ∈ s, f i = 1) : ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := one_le_prod_ge_one s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : f a = 1 := by nlinarith
    have hfs : ∏ i ∈ s, f i = 1 := by nlinarith
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hfa
    · exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hfs i his

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (det (1 - wSecond w Z)).re ≤ (det (1 - (wMean w Z)ᴴ * wMean w Z)).re ∧
      ((det (1 - wSecond w Z)).re = (det (1 - (wMean w Z)ᴴ * wMean w Z)).re ↔
        variance w Z = 0) := by
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs := h.sum_one
    rw [hne, Finset.sum_empty] at hs
    norm_num at hs
  have hV_psd : (variance w Z).PosSemidef := by
    rw [variance_eq_sum w Z h]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have hi : ((w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z))) =
        (w i : ℝ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
      simp
    rw [hi]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (h.pos i).le
  have hA_pd : (1 - wSecond w Z).PosDef := by
    rw [one_sub_wSecond_eq w Z h]
    refine Matrix.posDef_sum hm_ne fun i _ => ?_
    have hi : ((w i : ℂ) • (1 - (Z i)ᴴ * Z i)) = (w i : ℝ) • (1 - (Z i)ᴴ * Z i) := by
      simp
    rw [hi]
    exact (h.contr i).smul (h.pos i)
  set A : Matrix n n ℂ := 1 - wSecond w Z
  set V : Matrix n n ℂ := variance w Z
  have hB : 1 - (wMean w Z)ᴴ * wMean w Z = A + V := by
    dsimp [A, V, variance]
    abel
  rw [hB]
  let hA := hA_pd.isHermitian
  let U := hA.eigenvectorUnitary
  let lam := hA.eigenvalues
  have hlam_pos : ∀ k, 0 < lam k := hA_pd.eigenvalues_pos
  let d : n → ℝ := fun k => (Real.sqrt (lam k))⁻¹
  let dinv : n → ℝ := fun k => Real.sqrt (lam k)
  let D : Matrix n n ℂ := diagonal (fun k => (d k : ℂ))
  let Dinv : Matrix n n ℂ := diagonal (fun k => (dinv k : ℂ))
  set R : Matrix n n ℂ := (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)
  set Rinv : Matrix n n ℂ := (U : Matrix n n ℂ) * Dinv * star (U : Matrix n n ℂ)
  have hR_adj : Rᴴ = R := by
    dsimp [R]
    change star ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) = _
    rw [star_mul, star_mul, star_star, mul_assoc]
    have hD_adj : star D = D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij, eq_comm]
    rw [hD_adj]
  have hA_spec : A = (U : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hRAR : R * A * R = 1 := by
    rw [hA_spec]
    dsimp [R]
    rw [unitary_conj_mul, unitary_conj_mul]
    have hdiag : D * diagonal (fun k => (lam k : ℂ)) * D = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      have hpos := hlam_pos i
      have hsq : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
          = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) * (Real.sqrt (lam i))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
        _ = ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) * (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) := by
              ring
        _ = 1 := by rw [inv_mul_cancel₀ hsq, mul_inv_cancel₀ hsq, one_mul]
    rw [hdiag, mul_one]
    exact Unitary.coe_mul_star_self U
  have hR_inv1 : R * Rinv = 1 := by
    dsimp [R, Rinv]
    rw [unitary_conj_mul]
    have hdiag : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      have hsq : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
      norm_cast
      exact inv_mul_cancel₀ hsq
    rw [hdiag, mul_one]
    exact Unitary.coe_mul_star_self U
  have hR_inv2 : Rinv * R = 1 := by
    dsimp [R, Rinv]
    rw [unitary_conj_mul]
    have hdiag : Dinv * D = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      have hsq : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
      norm_cast
      exact mul_inv_cancel₀ hsq
    rw [hdiag, mul_one]
    exact Unitary.coe_mul_star_self U
  set M : Matrix n n ℂ := Rᴴ * V * R
  have hM_psd : M.PosSemidef := hV_psd.conjTranspose_mul_mul_same R
  have hRBR : R * (A + V) * R = 1 + M := by
    rw [mul_add, add_mul, hRAR]
    dsimp [M]
    rw [hR_adj]
  have hdetR : det R = ((∏ k, d k : ℝ) : ℂ) := by
    dsimp [R]
    rw [unitary_conj_det, det_diagonal]
    push_cast
    rfl
  set r : ℝ := ∏ k, d k
  have hr_pos : 0 < r := Finset.prod_pos fun k _ => inv_pos.mpr (Real.sqrt_pos.mpr (hlam_pos k))
  have hdetA_re : (det A).re = (r ^ 2)⁻¹ := by
    have h1 := congrArg det hRAR
    rw [det_mul, det_mul, det_one, hdetR] at h1
    have hA_real : det A = ((∏ i, lam i : ℝ) : ℂ) := by
      rw [hA.det_eq_prod_eigenvalues]
      push_cast; rfl
    have hA_re_eq : (det A).re = ∏ i, lam i := by
      rw [hA_real, Complex.ofReal_re]
    rw [hA_real, ← hA_re_eq] at h1
    have h1' : r * (det A).re * r = 1 := by exact_mod_cast h1
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    field_simp [hr2]
    linarith [show r * (det A).re * r = r ^ 2 * (det A).re by ring]
  let μ := hM_psd.isHermitian.eigenvalues
  have hμ_nonneg : ∀ k, 0 ≤ μ k := hM_psd.eigenvalues_nonneg
  have hdet1M : det (1 + M) = ((∏ k, (1 + μ k) : ℝ) : ℂ) := by
    let Um := hM_psd.isHermitian.eigenvectorUnitary
    have hM_spec : M = (Um : Matrix n n ℂ) * diagonal (fun k => (μ k : ℂ)) * star (Um : Matrix n n ℂ) := by
      simpa [Um, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM_psd.isHermitian.spectral_theorem
    have h1_eq : (1 : Matrix n n ℂ) = (Um : Matrix n n ℂ) * 1 * star (Um : Matrix n n ℂ) := by
      rw [mul_one]
      exact (Unitary.coe_mul_star_self Um).symm
    conv_lhs => rw [hM_spec, h1_eq]
    rw [← add_mul, ← mul_add, unitary_conj_det]
    have h1d : (1 : Matrix n n ℂ) + diagonal (fun k => (μ k : ℂ)) =
        diagonal (fun k => ((1 + μ k : ℝ) : ℂ)) := by
      rw [← diagonal_one, diagonal_add]
      congr 1
      ext k
      simp
    rw [h1d, det_diagonal]
    push_cast
    rfl
  have hdetB_re : (det (A + V)).re = (r ^ 2)⁻¹ * ∏ k, (1 + μ k) := by
    have h1 := congrArg det hRBR
    rw [det_mul, det_mul, hdetR, hdet1M] at h1
    have hB_pd : (A + V).PosDef := hA_pd.add_posSemidef hV_psd
    have hB_real : det (A + V) = ((∏ i, hB_pd.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      rw [hB_pd.isHermitian.det_eq_prod_eigenvalues]
      push_cast; rfl
    have hB_re_eq : (det (A + V)).re = ∏ i, hB_pd.isHermitian.eigenvalues i := by
      rw [hB_real, Complex.ofReal_re]
    rw [hB_real, ← hB_re_eq] at h1
    have h1' : r * (det (A + V)).re * r = ∏ k, (1 + μ k) := by exact_mod_cast h1
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    field_simp [hr2]
    linarith [show r * (det (A + V)).re * r = r ^ 2 * (det (A + V)).re by ring]
  have hprod_ge : 1 ≤ ∏ k, (1 + μ k) :=
    one_le_prod_ge_one Finset.univ (fun k => 1 + μ k) fun k _ => by linarith [hμ_nonneg k]
  have hrinv_pos : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (pow_pos hr_pos 2)
  refine ⟨?_, ?_⟩
  · rw [hdetA_re, hdetB_re]
    simpa using mul_le_mul_of_nonneg_left hprod_ge hrinv_pos.le
  · rw [hdetA_re, hdetB_re]
    constructor
    · intro heq
      have hprod_eq : ∏ k, (1 + μ k) = 1 := by
        have := congrArg (fun x => r ^ 2 * x) heq
        rw [mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne'), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul] at this
        exact this.symm
      have hμ_zero : ∀ k, μ k = 0 := by
        have h1_le : ∀ k ∈ (Finset.univ : Finset n), 1 ≤ 1 + μ k := fun k _ => by linarith [hμ_nonneg k]
        have := prod_eq_one_of_ge_one Finset.univ (fun k => 1 + μ k) h1_le hprod_eq
        intro k
        linarith [this k (Finset.mem_univ k)]
      have hM_zero : M = 0 :=
        hM_psd.isHermitian.eigenvalues_eq_zero_iff.mp (funext hμ_zero)
      calc V = 1 * V * 1 := by simp
        _ = (Rinv * R) * V * (R * Rinv) := by rw [hR_inv2, hR_inv1]
        _ = Rinv * (R * V * R) * Rinv := by simp only [mul_assoc]
        _ = Rinv * M * Rinv := by rw [show M = Rᴴ * V * R from rfl, hR_adj]
        _ = 0 := by rw [hM_zero, mul_zero, zero_mul]
    · intro hV0
      have hM0 : M = 0 := by rw [show M = Rᴴ * V * R from rfl, hV0, mul_zero, zero_mul]
      have hμ0 : μ = 0 := hM_psd.isHermitian.eigenvalues_eq_zero_iff.mpr hM0
      have hprod1 : ∏ k, (1 + μ k) = 1 := by simp [hμ0]
      rw [hprod1, mul_one]
