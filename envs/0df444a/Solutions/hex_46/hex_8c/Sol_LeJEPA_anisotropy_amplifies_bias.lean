-- Prove2me | solution 1 for LeJEPA.anisotropy_amplifies_bias
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T17:28:05.104824+00:00
-- url     : https://prove2.me/submissions/9c757160-ac28-4b91-b475-6793ce40b296

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

/-- For a real symmetric matrix `G` and `lam` with `G + lam • 1` invertible on an eigenvector `v`
of eigenvalue `μ` with `μ + lam ≠ 0`, the ridge shrinkage `(G + lam)⁻¹ G v - v` equals
`-(lam / (μ + lam)) • v`. -/
theorem LeJEPAAux.ridge_eigen {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (lam μ : ℝ) (v : Fin K → ℝ)
    (hG : G *ᵥ v = μ • v) (hdet : IsUnit (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ)).det)
    (hμ : μ + lam ≠ 0) :
    ((G + lam • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ * G) *ᵥ v - v = (-(lam / (μ + lam))) • v := by
  have h1 : (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ)) *ᵥ v = (μ + lam) • v := by
    rw [Matrix.add_mulVec, hG, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  have h2 : (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ v = (μ + lam)⁻¹ • v := by
    have : (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ ((μ + lam) • v) = v := by
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at this
    calc (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ v
        = (μ + lam)⁻¹ • ((μ + lam) • ((G + lam • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ v)) := by
          rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ + lam)⁻¹ • v := by rw [this]
  rw [← Matrix.mulVec_mulVec, hG, Matrix.mulVec_smul, h2, smul_smul]
  have : μ * (μ + lam)⁻¹ - 1 = -(lam / (μ + lam)) := by field_simp; ring
  rw [← this, sub_smul, one_smul]

theorem solution {N K : ℕ} (hK : 0 < K) (Zaniso Ziso : Matrix (Fin N) (Fin K) ℝ)
    (hspan : LinearMap.range (Matrix.toLin' Zaniso) = LinearMap.range (Matrix.toLin' Ziso))
    (hiso : Zisoᵀ * Ziso = ((Zanisoᵀ * Zaniso).trace / K) • (1 : Matrix (Fin K) (Fin K) ℝ))
    (haniso : Zanisoᵀ * Zaniso ≠ ((Zanisoᵀ * Zaniso).trace / K) • (1 : Matrix (Fin K) (Fin K) ℝ))
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ β : Fin K → ℝ, ‖WithLp.toLp 2 (ridgeBias Ziso lam β)‖ < ‖WithLp.toLp 2 (ridgeBias Zaniso lam β)‖ := by
  classical
  set G : Matrix (Fin K) (Fin K) ℝ := Zanisoᵀ * Zaniso with hGdef
  set m : ℝ := G.trace / K with hm
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hGpsd : G.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Zaniso
    simpa [hGdef, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hGh : G.IsHermitian := hGpsd.isHermitian
  -- eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ hGh.eigenvalues i := fun i => hGpsd.eigenvalues_nonneg i
  have htrace : G.trace = ∑ i, hGh.eigenvalues i := by
    have := hGh.trace_eq_sum_eigenvalues
    simpa using this
  -- some eigenvalue is strictly below the mean
  have hex : ∃ i, hGh.eigenvalues i < m := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ i, hGh.eigenvalues i = m := by
      have hsum : ∑ i, (hGh.eigenvalues i - m) = 0 := by
        rw [Finset.sum_sub_distrib, ← htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hm]
        field_simp
        ring
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hcon i))).mp hsum
      intro i
      have := hz i (Finset.mem_univ i)
      linarith
    apply haniso
    -- G = m • 1 since all eigenvalues equal m
    have hspec := hGh.spectral_theorem
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hGh.eigenvalues) : Matrix (Fin K) (Fin K) ℝ)
        = m • (1 : Matrix (Fin K) (Fin K) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hall]
      · simp [hij, Matrix.one_apply_ne hij]
    rw [hspec, hdiag]
    simp [Unitary.conjStarAlgAut_apply]
  obtain ⟨i, hi⟩ := hex
  set μ := hGh.eigenvalues i with hμdef
  have hμ0 : 0 ≤ μ := hev_nonneg i
  let v : Fin K → ℝ := (hGh.eigenvectorBasis i).ofLp
  have hv : G *ᵥ v = μ • v := by
    have := hGh.mulVec_eigenvectorBasis i
    simpa [v, hμdef] using this
  have hvnorm : ‖WithLp.toLp 2 v‖ = 1 := by
    have := hGh.eigenvectorBasis.orthonormal.1 i
    simpa [v] using this
  have hm0 : 0 ≤ m := by
    rw [hm]; apply div_nonneg _ hKpos.le
    rw [htrace]; exact Finset.sum_nonneg (fun i _ => hev_nonneg i)
  -- invertibility
  have hdetG : IsUnit (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ)).det := by
    have hpd : (G + lam • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef := by
      have h1 : (lam • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
      exact Matrix.PosDef.posSemidef_add hGpsd h1
    exact hpd.det_pos.ne'.isUnit
  set Gi : Matrix (Fin K) (Fin K) ℝ := Zisoᵀ * Ziso with hGidef
  have hviso : Gi *ᵥ v = m • v := by
    rw [hiso, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdetGi : IsUnit (Gi + lam • (1 : Matrix (Fin K) (Fin K) ℝ)).det := by
    have : Gi + lam • (1 : Matrix (Fin K) (Fin K) ℝ) = (m + lam) • 1 := by
      rw [hiso, add_smul]
    rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by linarith)).isUnit
  refine ⟨v, ?_⟩
  have e1 : ridgeBias Zaniso lam v = (-(lam / (μ + lam))) • v :=
    LeJEPAAux.ridge_eigen G lam μ v hv hdetG (by linarith)
  have e2 : ridgeBias Ziso lam v = (-(lam / (m + lam))) • v :=
    LeJEPAAux.ridge_eigen Gi lam m v hviso hdetGi (by linarith)
  rw [e1, e2, WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul, hvnorm, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
    abs_of_pos (div_pos hlam (by linarith)), abs_of_pos (div_pos hlam (by linarith))]
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)
