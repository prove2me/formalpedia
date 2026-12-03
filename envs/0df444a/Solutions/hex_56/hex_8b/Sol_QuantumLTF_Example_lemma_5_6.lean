-- Prove2me | solution 1 for QuantumLTF.Example.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:47:20.450269+00:00
-- url     : https://prove2.me/submissions/4c0a767a-b0d3-41de-b0ae-6ef203d18897

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open QAlgorithms QuantumLTF.Example

namespace LipschitzQEX
-- The reflection construction is adapted from the continuous Theorem 5.12.
section Householder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def householderFun (v : H) (f : H) : H :=
  ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) • (inner ℂ v f • v) - f

lemma householderFun_invol {v : H} (hv : v ≠ 0) (f : H) :
    householderFun v (householderFun v f) = f := by
  unfold householderFun
  have h_in : inner ℂ v (((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v) - f) = inner ℂ v f := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    push_cast
    have hv_c : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    field_simp [hv_c]
    ring
  rw [h_in]
  abel

lemma householderFun_norm {v : H} (hv : v ≠ 0) (f : H) :
    ‖householderFun v f‖ = ‖f‖ := by
  have hv2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  unfold householderFun
  rw [@norm_sub_sq ℂ H]
  have h_t1 : ‖((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v)‖ ^ 2 =
      4 / ‖v‖ ^ 2 * ‖inner ℂ v f‖ ^ 2 := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [hv2]
    ring
  have h_t2 : RCLike.re (inner ℂ (((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v)) f) =
      2 / ‖v‖ ^ 2 * ‖inner ℂ v f‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_left]
    simp only [Complex.conj_ofReal]
    have h_conj : (starRingEnd ℂ) (inner ℂ v f) * inner ℂ v f = ((‖inner ℂ v f‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h_conj, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  rw [h_t1, h_t2]
  ring

noncomputable def householderEquiv {v : H} (hv : v ≠ 0) : H ≃ₗᵢ[ℂ] H where
  toFun := householderFun v
  invFun := householderFun v
  left_inv := householderFun_invol hv
  right_inv := householderFun_invol hv
  map_add' x y := by
    unfold householderFun
    rw [inner_add_right, add_smul, smul_add]
    abel
  map_smul' c x := by
    unfold householderFun
    rw [inner_smul_right, RingHom.id_apply, smul_smul, smul_smul, smul_sub, smul_smul]
    congr 1
    ring_nf
  norm_map' := householderFun_norm hv

lemma householderEquiv_apply_of_real_inner {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (him : (inner ℂ x y).im = 0) (hre : 0 ≤ (inner ℂ x y).re) :
    ∃ hv : x + y ≠ 0, householderEquiv hv x = y := by
  have h_sq : ‖x + y‖ ^ 2 = 2 * (1 + (inner ℂ x y).re) := by
    rw [@norm_add_sq ℂ H, hx, hy]
    simp only [RCLike.re_to_complex]
    ring
  have hv_pos : 2 ≤ ‖x + y‖ ^ 2 := by linarith
  have hv : x + y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_pos
    norm_num at hv_pos
  refine ⟨hv, ?_⟩
  change householderFun (x + y) x = y
  unfold householderFun
  have h_in : inner ℂ (x + y) x = ((1 + (inner ℂ x y).re : ℝ) : ℂ) := by
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, hx]
    have hyx : inner ℂ y x = inner ℂ x y := by
      rw [← inner_conj_symm y x, Complex.conj_eq_iff_im.mpr him]
    rw [hyx, Complex.ext_iff]
    simp [him]
  rw [h_in, h_sq, smul_smul]
  have h1 : ((2 / (2 * (1 + (inner ℂ x y).re)) : ℝ) : ℂ) * ((1 + (inner ℂ x y).re : ℝ) : ℂ) = 1 := by
    have hden_r : (1 + (inner ℂ x y).re : ℝ) ≠ 0 := by linarith
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hden_r]
  rw [h1, one_smul]
  abel

private lemma normalized_sub_le {a b : H} (ha : Real.sqrt 2 ≤ ‖a‖)
    (hb : Real.sqrt 2 ≤ ‖b‖) :
    ‖((‖a‖⁻¹ : ℝ) : ℂ) • a - ((‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤
      ‖a - b‖ / Real.sqrt 2 := by
  let u : H := ((‖a‖⁻¹ : ℝ) : ℂ) • a
  let v : H := ((‖b‖⁻¹ : ℝ) : ℂ) • b
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha0 := hs.trans_le ha
  have hb0 := hs.trans_le hb
  have hu : ‖u‖ = 1 := by
    rw [show u = _ by rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ ha0.ne'
  have hv : ‖v‖ = 1 := by
    rw [show v = _ by rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hb0.ne'
  have hre : (inner ℂ a b).re = ‖a‖ * ‖b‖ * (inner ℂ u v).re := by
    change (inner ℂ a b).re = ‖a‖ * ‖b‖ *
      (inner ℂ (((‖a‖⁻¹ : ℝ) : ℂ) • a) (((‖b‖⁻¹ : ℝ) : ℂ) • b)).re
    rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
    field_simp [ha0.ne', hb0.ne'] <;> ring
  have hd : ‖a - b‖ ^ 2 = (‖a‖ - ‖b‖) ^ 2 + ‖a‖ * ‖b‖ * ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) a b, norm_sub_sq (𝕜 := ℂ) u v, hu, hv]
    simp only [RCLike.re_to_complex]
    rw [hre]
    ring
  have hab : 2 ≤ ‖a‖ * ‖b‖ := calc
    2 = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    _ ≤ _ := by gcongr
  have hmul := mul_le_mul_of_nonneg_right hab (sq_nonneg ‖u - v‖)
  change ‖u - v‖ ≤ ‖a - b‖ / Real.sqrt 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hd, hmul, sq_nonneg (‖a‖ - ‖b‖)]

lemma reflection_sub_le {φ ψ₁ ψ₂ : H} (hφ : ‖φ‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (h2 : ‖ψ₂‖ = 1) (hre1 : 0 ≤ (inner ℂ φ ψ₁).re) (hre2 : 0 ≤ (inner ℂ φ ψ₂).re)
    (hv1 : φ + ψ₁ ≠ 0) (hv2 : φ + ψ₂ ≠ 0) (f : H) :
    ‖householderEquiv hv1 f - householderEquiv hv2 f‖ ≤ 2 * Real.sqrt 2 * ‖ψ₁ - ψ₂‖ * ‖f‖ := by
  let v₁ := φ + ψ₁
  let v₂ := φ + ψ₂
  let u₁ : H := ((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁
  let u₂ : H := ((‖v₂‖⁻¹ : ℝ) : ℂ) • v₂
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1)
  have hu₂ : ‖u₂‖ = 1 := by
    simp [u₂, norm_smul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv2)
  have hv₁_ge : Real.sqrt 2 ≤ ‖v₁‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v₁)]
    refine Real.sqrt_le_sqrt ?_
    change 2 ≤ ‖φ + ψ₁‖ ^ 2
    rw [@norm_add_sq ℂ H, hφ, h1]
    simp only [RCLike.re_to_complex]
    linarith
  have hv₂_ge : Real.sqrt 2 ≤ ‖v₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v₂)]
    refine Real.sqrt_le_sqrt ?_
    change 2 ≤ ‖φ + ψ₂‖ ^ 2
    rw [@norm_add_sq ℂ H, hφ, h2]
    simp only [RCLike.re_to_complex]
    linarith
  have hu_diff : ‖u₁ - u₂‖ ≤ ‖ψ₁ - ψ₂‖ / Real.sqrt 2 := by
    have H := normalized_sub_le hv₁_ge hv₂_ge
    have he : v₁ - v₂ = ψ₁ - ψ₂ := by dsimp [v₁, v₂]; abel
    rw [he] at H
    exact H
  have h_eq : ∀ {v : H} (hv : v ≠ 0),
      householderEquiv hv f = (2 : ℂ) • (inner ℂ (((‖v‖⁻¹ : ℝ) : ℂ) • v) f • (((‖v‖⁻¹ : ℝ) : ℂ) • v)) - f := by
    intro v hv
    change householderFun v f = _
    unfold householderFun
    rw [inner_smul_left, smul_smul, smul_smul]
    congr 1
    simp only [Complex.conj_ofReal]
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    push_cast
    simp only [smul_smul]
    congr 1
    field_simp [hvn]
  rw [h_eq hv1, h_eq hv2]
  change ‖((2 : ℂ) • (inner ℂ u₁ f • u₁) - f) - ((2 : ℂ) • (inner ℂ u₂ f • u₂) - f)‖ ≤ _
  have h_sub : ((2 : ℂ) • (inner ℂ u₁ f • u₁) - f) - ((2 : ℂ) • (inner ℂ u₂ f • u₂) - f) =
      (2 : ℂ) • (inner ℂ (u₁ - u₂) f • u₁ + inner ℂ u₂ f • (u₁ - u₂)) := by
    rw [inner_sub_left, sub_smul, smul_sub, smul_add, smul_sub]
    module
  rw [h_sub, norm_smul, Complex.norm_ofNat]
  calc 2 * ‖inner ℂ (u₁ - u₂) f • u₁ + inner ℂ u₂ f • (u₁ - u₂)‖
      ≤ 2 * (‖inner ℂ (u₁ - u₂) f • u₁‖ + ‖inner ℂ u₂ f • (u₁ - u₂)‖) := by
        gcongr; exact norm_add_le _ _
    _ = 2 * (‖inner ℂ (u₁ - u₂) f‖ * ‖u₁‖ + ‖inner ℂ u₂ f‖ * ‖u₁ - u₂‖) := by
        simp [norm_smul]
    _ ≤ 2 * (‖u₁ - u₂‖ * ‖f‖ * 1 + (1 * ‖f‖) * ‖u₁ - u₂‖) := by
        rw [hu₁]
        gcongr
        · exact norm_inner_le_norm (u₁ - u₂) f
        · rw [← hu₂]; exact norm_inner_le_norm u₂ f
    _ = 4 * ‖u₁ - u₂‖ * ‖f‖ := by ring
    _ ≤ 4 * (‖ψ₁ - ψ₂‖ / Real.sqrt 2) * ‖f‖ := by gcongr
    _ = _ := by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        _ = (2 * (Real.sqrt 2 * Real.sqrt 2)) * (‖ψ₁ - ψ₂‖ / Real.sqrt 2) * ‖f‖ := by rw [hs2]; ring
        _ = _ := by field_simp [hs] <;> ring

end Householder
end LipschitzQEX

open LipschitzQEX

theorem solution :
    ∀ {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (z0 : ι)
      (ψ : SignString m → EuclideanSpace ℂ ι),
      (∀ z, ‖ψ z‖ = 1) →
      (∀ z, (inner ℂ (ket z0) (ψ z)).im = 0 ∧ (inner ℂ (ket z0) (ψ z)).re ∈ Set.Icc 0 1) →
      ∃ U : SignString m → Matrix ι ι ℂ,
        (∀ z, U z ∈ Matrix.unitaryGroup ι ℂ ∧ act (U z) (ket z0) = ψ z) ∧
        ∀ z z', specNorm (U z - U z') ≤ 2 * Real.sqrt 2 * ‖ψ z - ψ z'‖ := by
  intro m ι _ _ z0 ψ hψ hinner
  let e := ket z0
  have he : ‖e‖ = 1 := by simp [e, ket]
  have refl (z : SignString m) : ∃ hv : e + ψ z ≠ 0, householderEquiv hv e = ψ z :=
    householderEquiv_apply_of_real_inner he (hψ z) (hinner z).1 (hinner z).2.1
  let V (z : SignString m) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    householderEquiv (refl z).choose
  let A := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let U (z : SignString m) : Matrix ι ι ℂ := A.symm (V z : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  have hA (z : SignString m) : A (U z) = (V z : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    A.apply_symm_apply _
  refine ⟨U, ?_, ?_⟩
  · intro z
    constructor
    · have hV : (V z : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∈ unitary _ :=
        (Unitary.linearIsometryEquiv.symm (V z)).property
      exact Unitary.map_mem A.symm hV
    · change A (U z) e = ψ z
      rw [hA]
      exact (refl z).choose_spec
  · intro z z'
    change ‖A (U z - U z')‖ ≤ _
    rw [map_sub, hA, hA]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    change ‖V z f - V z' f‖ ≤ _
    exact reflection_sub_le he (hψ z) (hψ z') (hinner z).2.1 (hinner z').2.1
      (refl z).choose (refl z').choose f
