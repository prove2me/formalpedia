-- Prove2me | solution 1 for BosonicLearn.passive_gaussian_fugacity
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T10:23:51.906618+00:00
-- url     : https://prove2.me/submissions/cc988df6-356b-4ac6-9bdc-e85704f5107f

import Mathlib
import Definitions.hex_ad.hex_0d.Def_BosonicLearn_fugacityCoeff
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_82.hex_4d.Thm_BosonicResources_gaussian_quadratic_fourier
import Theorems.hex_3a.hex_d2.Thm_BosonicResources_gaussian_quadratic_moment
import Theorems.hex_60.hex_4a.Thm_BosonicResources_gaussian_integrable_posDef
import Theorems.hex_0f.hex_fe.Thm_BosonicLearn_fugacity_isGaussianState
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ComplexOrder

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open MeasureTheory

open BosonicLearn BosonicResources

noncomputable section

/-!
# Every passive Gaussian state has a fugacity matrix

Outline. Let `ρ` be passive, Gaussian with mean `μ` and covariance `Σ`.

1. `passive_gauge_invariance`: `μ = 0` and `Σ = ½ [[Re C, −Im C], [Im C, Re C]]` for a Hermitian `C` (`Cmat`).
2. The inversion formula (`inversion`, from `weyl_parseval` with a matrix unit) expresses `⟨u|ρ|v⟩` as a
   Gaussian integral of `χ_ρ(ξ) · conj ⟨v|W(ξ)|u⟩`.  On the vacuum and one-photon sectors the Weyl kernel is
   explicit (`weyl_zero`, `weyl_one`), and the integrand is a polynomial of degree `≤ 2` times
   `exp(−½ ξᵀGξ)`, `G = Σ + ½·1` (`Gmat`).
3. Integrability of the vacuum integrand forces `G ≻ 0`; the Gaussian second moments give
   `(2π)ⁿ ⟨e_j|ρ|e_k⟩ = Z (δ_jk − E[z̄_k z_j])` in terms of `G⁻¹` (`analytic_core`).
4. `G = ½ realify (C + 1)` and `realify` is multiplicative, so `G⁻¹ = 2 realify ((C + 1)⁻¹)` and
   `⟨e_j|ρ|e_k⟩ = κ R_jk` with `R = 1 − 2 (C + 1)⁻¹`, `κ > 0`.
5. Positivity of `ρ` on the one-photon sector (`one_photon_form`) gives `R ⪰ 0`; `1 − R = 2 (C + 1)⁻¹ ≻ 0`;
   and `(1 + R)(1 − R)⁻¹ = C`.
6. `fugacity_isGaussianState R` is a state with the same characteristic function as `ρ`, hence equal to `ρ`
   (`state_ext_characteristic`).
-/

/-! ### Matrix units and the inversion formula -/

/-- The matrix unit `|u₀⟩⟨v₀|`. -/
private def unitMat {I : Type} [DecidableEq I] (u₀ v₀ : I) : Matrix I I ℂ :=
  fun u v => if u = u₀ ∧ v = v₀ then 1 else 0

/-- A matrix unit is trace class (a nuclear expansion with a single term). -/
private lemma unitMat_traceClass {I : Type} [DecidableEq I] (u₀ v₀ : I) :
    IsTraceClass (unitMat u₀ v₀) := by
  refine ⟨{
    left := fun m => if m = 0 then lp.single 2 u₀ (1 : ℂ) else 0
    right := fun m => if m = 0 then lp.single 2 v₀ (1 : ℂ) else 0
    summable := summable_of_ne_finset_zero (s := {0}) fun m hm => by
      have : m ≠ 0 := by simpa using hm
      simp [this]
    coefficients := ?_ }⟩
  intro i j
  rw [tsum_eq_single 0 (fun m hm => by simp [hm])]
  simp only [if_true, lp.single_apply, unitMat]
  by_cases hi : i = u₀ <;> by_cases hj : j = v₀ <;> simp [hi, hj]

/-- The characteristic function of `|u₀⟩⟨v₀|` is the Weyl kernel `⟨v₀|W(ξ)|u₀⟩`. -/
private lemma unitMat_char {n : ℕ} (u₀ v₀ : Occupation (Fin n))
    (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorCharacteristic (unitMat u₀ v₀) ξ = oscillatorWeylKernel ξ v₀ u₀ := by
  unfold oscillatorCharacteristic
  have hin : ∀ u : Occupation (Fin n), ∑' v, unitMat u₀ v₀ u v * oscillatorWeylKernel ξ v u =
      if u = u₀ then oscillatorWeylKernel ξ v₀ u₀ else 0 := by
    intro u
    by_cases hu : u = u₀
    · subst hu
      rw [if_pos rfl, tsum_eq_single v₀ (fun v hv => by simp [unitMat, hv])]
      simp [unitMat]
    · rw [if_neg hu]
      simp [unitMat, hu]
  simp only [hin]
  rw [tsum_eq_single u₀ (fun u hu => by simp [hu]), if_pos rfl]

/-- The Hilbert–Schmidt pairing with `|u₀⟩⟨v₀|` is the matrix element `A u₀ v₀`. -/
private lemma unitMat_pairing {I : Type} [DecidableEq I] (A : Matrix I I ℂ) (u₀ v₀ : I) :
    ∑' u, ∑' v, A u v * star (unitMat u₀ v₀ u v) = A u₀ v₀ := by
  have hin : ∀ u : I, ∑' v, A u v * star (unitMat u₀ v₀ u v) =
      if u = u₀ then A u₀ v₀ else 0 := by
    intro u
    by_cases hu : u = u₀
    · subst hu
      rw [if_pos rfl, tsum_eq_single v₀ (fun v hv => by simp [unitMat, hv])]
      simp [unitMat]
    · rw [if_neg hu]
      simp [unitMat, hu]
  simp only [hin]
  rw [tsum_eq_single u₀ (fun u hu => by simp [hu]), if_pos rfl]

/-- **Inversion formula** for the Fock matrix elements of a trace-class array:
`(2π)ⁿ ⟨u₀|A|v₀⟩ = ∫ χ_A(ξ) conj ⟨v₀|W(ξ)|u₀⟩ dξ`. -/
private lemma inversion {n : ℕ} (A : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hA : IsTraceClass A) (u₀ v₀ : Occupation (Fin n)) :
    Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic A ξ * star (oscillatorWeylKernel ξ v₀ u₀)) ∧
    ∫ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic A ξ * star (oscillatorWeylKernel ξ v₀ u₀) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * A u₀ v₀ := by
  obtain ⟨-, -, -, -, hint, hval⟩ := weyl_parseval A (unitMat u₀ v₀) hA (unitMat_traceClass u₀ v₀)
  simp only [unitMat_char] at hint hval
  rw [unitMat_pairing] at hval
  exact ⟨hint, hval⟩

/-! ### Weyl kernels on the vacuum and one-photon sectors -/

private lemma disp_00 (z : ℂ) :
    displacementMatrix z 0 0 = ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) := by
  simp [displacementMatrix]

private lemma disp_10 (z : ℂ) :
    displacementMatrix z 1 0 = z * ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) := by
  simp [displacementMatrix]
  ring

private lemma disp_01 (z : ℂ) :
    displacementMatrix z 0 1 = -star z * ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) := by
  simp [displacementMatrix]
  ring

private lemma disp_11 (z : ℂ) :
    displacementMatrix z 1 1 = (1 - z * star z) * ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) := by
  simp [displacementMatrix, Finset.sum_range_succ]
  ring

/-- The complex amplitude `z_j = (−ξ_{p,j} + i ξ_{q,j})/√2` of the Weyl kernel. -/
private def zc {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (j : Fin n) : ℂ :=
  (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

private lemma weyl_eq {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (u v : Occupation (Fin n)) :
    oscillatorWeylKernel ξ u v = ∏ j, displacementMatrix (zc ξ j) (u j) (v j) := rfl

/-- `⟨0|W(ξ)|0⟩ = exp(−|ξ|²/4)`. -/
private lemma weyl_zero {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorWeylKernel ξ (0 : Occupation (Fin n)) 0 =
      ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) := by
  have hz : ∀ j : Fin n, Complex.normSq (zc ξ j) = (ξ (j, 1) ^ 2 + ξ (j, 0) ^ 2) / 2 := by
    intro j
    unfold zc
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    congr 1
    simp [Complex.normSq_apply]
    ring
  rw [weyl_eq]
  simp only [Pi.zero_apply, disp_00, hz]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  ring

/-- `⟨e_k|W(ξ)|e_j⟩ = (δ_jk − z_k conj z_j) ⟨0|W(ξ)|0⟩`. -/
private lemma weyl_one {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (j k : Fin n) :
    oscillatorWeylKernel ξ (Pi.single k 1 : Occupation (Fin n)) (Pi.single j 1) =
      ((if j = k then 1 else 0) - zc ξ k * star (zc ξ j)) *
        oscillatorWeylKernel ξ (0 : Occupation (Fin n)) 0 := by
  rw [weyl_eq, weyl_eq]
  by_cases hjk : j = k
  · subst hjk
    have hfac : ∀ i : Fin n, displacementMatrix (zc ξ i) ((Pi.single j 1 : Occupation (Fin n)) i)
        ((Pi.single j 1 : Occupation (Fin n)) i) =
        (if i = j then 1 - zc ξ j * star (zc ξ j) else 1) *
          displacementMatrix (zc ξ i) ((0 : Occupation (Fin n)) i) ((0 : Occupation (Fin n)) i) := by
      intro i
      by_cases hi : i = j
      · subst hi
        simp [disp_11, disp_00]
      · simp [hi]
    simp only [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]
    simp
  · have hfac : ∀ i : Fin n, displacementMatrix (zc ξ i) ((Pi.single k 1 : Occupation (Fin n)) i)
        ((Pi.single j 1 : Occupation (Fin n)) i) =
        ((if i = k then zc ξ k else 1) * (if i = j then -star (zc ξ j) else 1)) *
          displacementMatrix (zc ξ i) ((0 : Occupation (Fin n)) i) ((0 : Occupation (Fin n)) i) := by
      intro i
      by_cases hik : i = k
      · subst hik
        have hij : i ≠ j := fun h => hjk h.symm
        simp [hij, disp_10, disp_00]
      · by_cases hij : i = j
        · subst hij
          simp [hik, disp_01, disp_00]
        · simp [hik, hij]
    simp only [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k,
      Finset.prod_ite_eq' Finset.univ j]
    simp [hjk]

/-! ### The analytic core: matrix elements from Gaussian integrals -/

/-- `conj z_k · z_j` as a quadratic polynomial in the real coordinates. -/
private lemma zc_mul {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (j k : Fin n) :
    star (zc ξ k) * zc ξ j = (1 / 2 : ℂ) * ((ξ (k, 1) : ℂ) * (ξ (j, 1) : ℂ) +
      (ξ (k, 0) : ℂ) * (ξ (j, 0) : ℂ) +
      Complex.I * ((ξ (k, 0) : ℂ) * (ξ (j, 1) : ℂ) - (ξ (k, 1) : ℂ) * (ξ (j, 0) : ℂ))) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold zc
  rw [div_eq_mul_inv, div_eq_mul_inv, star_mul', star_inv₀]
  simp only [star_add, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((-(ξ (k, 1) : ℂ) + -Complex.I * (ξ (k, 0) : ℂ)) *
    (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ))) * h2 +
    (-(ξ (k, 0) : ℂ) * (ξ (j, 0) : ℂ) / 2) * Complex.I_sq

/-- Linearity of the integral for the specific combination used below. -/
private lemma integral_lincomb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f0 f1 f2 f3 f4 : α → ℂ} (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (c : ℂ) :
    ∫ x, (c * f0 x - (1 / 2 : ℂ) * (f1 x + f2 x + Complex.I * (f3 x - f4 x))) ∂μ =
      c * ∫ x, f0 x ∂μ - (1 / 2 : ℂ) * (∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ +
        Complex.I * (∫ x, f3 x ∂μ - ∫ x, f4 x ∂μ)) := by
  have hA1 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have hA2 : Integrable (fun x => f3 x - f4 x) μ := h3.sub h4
  have hA3 : Integrable (fun x => Complex.I * (f3 x - f4 x)) μ := hA2.const_mul _
  have hA4 : Integrable (fun x => f1 x + f2 x + Complex.I * (f3 x - f4 x)) μ := hA1.add hA3
  rw [integral_sub (h0.const_mul c) (hA4.const_mul _), integral_const_mul, integral_const_mul,
    integral_add hA1 hA3, integral_add h1 h2, integral_const_mul, integral_sub h3 h4]

/-- The pointwise form of the integrand of the inversion formula on the one-photon sector. -/
private lemma integrand_one {n : ℕ} (A : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hχ : ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic A ξ * ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) =
        ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ))
    (j k : Fin n) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic A ξ *
        star (oscillatorWeylKernel ξ (Pi.single k 1 : Occupation (Fin n)) (Pi.single j 1)) =
      (if j = k then (1 : ℂ) else 0) * ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (((ξ (k, 1) * ξ (j, 1) * Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) +
          ((ξ (k, 0) * ξ (j, 0) * Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) +
          Complex.I * (((ξ (k, 0) * ξ (j, 1) * Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) -
            ((ξ (k, 1) * ξ (j, 0) * Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ))) := by
  rw [weyl_one, weyl_zero, star_mul', star_sub, star_mul', star_star, Complex.star_def,
    Complex.conj_ofReal]
  have hδ : (starRingEnd ℂ) (if j = k then (1 : ℂ) else 0) = if j = k then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [hδ, ← Complex.star_def, zc_mul]
  have h := hχ ξ
  simp only [Complex.ofReal_mul]
  linear_combination ((if j = k then (1 : ℂ) else 0) - (1 / 2 : ℂ) * ((ξ (k, 1) : ℂ) * (ξ (j, 1) : ℂ) +
      (ξ (k, 0) : ℂ) * (ξ (j, 0) : ℂ) +
      Complex.I * ((ξ (k, 0) : ℂ) * (ξ (j, 1) : ℂ) - (ξ (k, 1) : ℂ) * (ξ (j, 0) : ℂ)))) * h

/-- **Analytic core.** If the characteristic function of a trace-class array `A` times the vacuum
kernel is `exp(−½ ξᵀGξ)` for a real symmetric `G`, then `G` is positive definite and the one-photon
matrix elements of `A` are given by the second moments of the Gaussian with covariance `G⁻¹`. -/
private lemma analytic_core {n : ℕ} (A : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hA : IsTraceClass A) (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (hG : G.IsSymm)
    (hχ : ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic A ξ * ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) =
        ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ)) :
    G.PosDef ∧ ∀ j k : Fin n,
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * A (Pi.single j 1) (Pi.single k 1) =
        ((Real.sqrt ((2 * Real.pi) ^ (Fintype.card (Fin n × Fin 2)) / G.det) : ℝ) : ℂ) *
          ((if j = k then (1 : ℂ) else 0) - (1 / 2 : ℂ) * ((G⁻¹ (k, 1) (j, 1) : ℂ) +
            (G⁻¹ (k, 0) (j, 0) : ℂ) +
            Complex.I * ((G⁻¹ (k, 0) (j, 1) : ℂ) - (G⁻¹ (k, 1) (j, 0) : ℂ)))) := by
  -- positive definiteness from the integrability of the vacuum integrand
  have hpd : G.PosDef := by
    obtain ⟨hint, -⟩ := inversion A hA 0 0
    have hfun : (fun ξ : Fin n × Fin 2 → ℝ => oscillatorCharacteristic A ξ *
        star (oscillatorWeylKernel ξ (0 : Occupation (Fin n)) 0)) =
        fun ξ => ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) := by
      funext ξ
      rw [weyl_zero, Complex.star_def, Complex.conj_ofReal, hχ ξ]
    rw [hfun] at hint
    have hre : Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
        Real.exp (-(ξ ⬝ᵥ (((1 / 2 : ℝ) • G) *ᵥ ξ)))) := by
      have h := hint.re
      refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
      show RCLike.re ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (G *ᵥ ξ))) : ℝ) : ℂ) =
        Real.exp (-(ξ ⬝ᵥ (((1 / 2 : ℝ) • G) *ᵥ ξ)))
      rw [RCLike.re_to_complex, Complex.ofReal_re, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      ring
    have hhalf := gaussian_integrable_posDef ((1 / 2 : ℝ) • G) (by
      rw [Matrix.IsSymm, Matrix.transpose_smul, hG.eq]) hre
    have h2 := hhalf.smul (a := (2 : ℝ)) (by norm_num)
    have e : (2 : ℝ) • ((1 / 2 : ℝ) • G) = G := by
      rw [smul_smul]
      norm_num
    rwa [e] at h2
  refine ⟨hpd, fun j k => ?_⟩
  set Z : ℝ := Real.sqrt ((2 * Real.pi) ^ (Fintype.card (Fin n × Fin 2)) / G.det) with hZ
  -- the zeroth moment
  obtain ⟨hint0, hval0⟩ := gaussian_quadratic_fourier G hpd 0
  have hfun0 : (fun x : Fin n × Fin 2 → ℝ =>
      Complex.exp (((-(1 / 2) * (x ⬝ᵥ (G *ᵥ x)) : ℝ) : ℂ) +
        Complex.I * (((0 : Fin n × Fin 2 → ℝ) ⬝ᵥ x : ℝ) : ℂ))) =
      fun x => ((Real.exp (-(1 / 2) * (x ⬝ᵥ (G *ᵥ x))) : ℝ) : ℂ) := by
    funext x
    rw [zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_exp]
  rw [hfun0] at hint0 hval0
  have hval0' : ∫ x : Fin n × Fin 2 → ℝ, ((Real.exp (-(1 / 2) * (x ⬝ᵥ (G *ᵥ x))) : ℝ) : ℂ) =
      (Z : ℂ) := by
    rw [hval0]
    simp [hZ]
  -- the second moments
  have hmom : ∀ a c : Fin n × Fin 2,
      Integrable (fun x : Fin n × Fin 2 → ℝ =>
        ((x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (G *ᵥ x))) : ℝ) : ℂ)) ∧
      ∫ x : Fin n × Fin 2 → ℝ, ((x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (G *ᵥ x))) : ℝ) : ℂ) =
        (Z : ℂ) * (G⁻¹ a c : ℂ) := by
    intro a c
    obtain ⟨hi, hv⟩ := gaussian_quadratic_moment G hpd a c
    refine ⟨hi.ofReal, ?_⟩
    rw [integral_complex_ofReal, hv]
    push_cast
    rfl
  obtain ⟨h11, v11⟩ := hmom (k, 1) (j, 1)
  obtain ⟨h00, v00⟩ := hmom (k, 0) (j, 0)
  obtain ⟨h01, v01⟩ := hmom (k, 0) (j, 1)
  obtain ⟨h10, v10⟩ := hmom (k, 1) (j, 0)
  obtain ⟨-, hinv⟩ := inversion A hA (Pi.single j 1) (Pi.single k 1)
  rw [← hinv]
  simp only [integrand_one A G hχ j k]
  rw [integral_lincomb hint0 h11 h00 h01 h10, hval0', v11, v00, v01, v10]
  ring

/-! ### The real form of a complex matrix in interleaved coordinates -/

/-- `realify H = [[Re H, −Im H], [Im H, Re H]]` in the interleaved index `(j, 0) = q_j`, `(j, 1) = p_j`. -/
private def realify {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun a b => if a.2 = 0 then (if b.2 = 0 then (H a.1 b.1).re else -(H a.1 b.1).im)
    else (if b.2 = 0 then (H a.1 b.1).im else (H a.1 b.1).re)

private lemma realify_00 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    realify H (j, 0) (k, 0) = (H j k).re := by simp [realify]

private lemma realify_01 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    realify H (j, 0) (k, 1) = -(H j k).im := by simp [realify]

private lemma realify_10 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    realify H (j, 1) (k, 0) = (H j k).im := by simp [realify]

private lemma realify_11 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    realify H (j, 1) (k, 1) = (H j k).re := by simp [realify]

/-- `realify` is multiplicative. -/
private lemma realify_mul {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℂ) :
    realify (H * K) = realify H * realify K := by
  have key : ∀ j l : Fin n,
      ((H * K) j l).re = ∑ k, ((H j k).re * (K k l).re - (H j k).im * (K k l).im) ∧
      ((H * K) j l).im = ∑ k, ((H j k).re * (K k l).im + (H j k).im * (K k l).re) := by
    intro j l
    constructor
    · rw [Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.mul_re _ _
    · rw [Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.mul_im _ _
  ext ⟨j, s⟩ ⟨l, r⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases s <;> fin_cases r
  · show realify (H * K) (j, 0) (l, 0) = ∑ k, (realify H (j, 0) (k, 0) * realify K (k, 0) (l, 0) +
      realify H (j, 0) (k, 1) * realify K (k, 1) (l, 0))
    simp only [realify_00, realify_01, realify_10, (key j l).1]
    exact Finset.sum_congr rfl fun k _ => by ring
  · show realify (H * K) (j, 0) (l, 1) = ∑ k, (realify H (j, 0) (k, 0) * realify K (k, 0) (l, 1) +
      realify H (j, 0) (k, 1) * realify K (k, 1) (l, 1))
    simp only [realify_00, realify_01, realify_11, (key j l).2]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · show realify (H * K) (j, 1) (l, 0) = ∑ k, (realify H (j, 1) (k, 0) * realify K (k, 0) (l, 0) +
      realify H (j, 1) (k, 1) * realify K (k, 1) (l, 0))
    simp only [realify_00, realify_10, realify_11, (key j l).2]
    exact Finset.sum_congr rfl fun k _ => by ring
  · show realify (H * K) (j, 1) (l, 1) = ∑ k, (realify H (j, 1) (k, 0) * realify K (k, 0) (l, 1) +
      realify H (j, 1) (k, 1) * realify K (k, 1) (l, 1))
    simp only [realify_01, realify_10, realify_11, (key j l).1]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- `realify` is unital. -/
private lemma realify_one {n : ℕ} : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨j, s⟩ ⟨k, r⟩
  fin_cases s <;> fin_cases r <;> by_cases h : j = k <;>
    simp [realify, Matrix.one_apply, h]

/-- The quadratic form of `realify H` at `x` is `Re (v† H v)` with `v = x_q + i x_p`. -/
private lemma realify_quad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n × Fin 2 → ℝ) :
    x ⬝ᵥ (realify H *ᵥ x) =
      (star (fun j => (x (j, 0) : ℂ) + Complex.I * (x (j, 1) : ℂ)) ⬝ᵥ
        (H *ᵥ fun j => (x (j, 0) : ℂ) + Complex.I * (x (j, 1) : ℂ))).re := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, realify_00,
    realify_01, realify_10, realify_11, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- If the real form of a Hermitian matrix is positive definite, so is the matrix. -/
private lemma posDef_of_realify {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (hpd : (realify H).PosDef) : H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
  set x : Fin n × Fin 2 → ℝ := fun a => if a.2 = 0 then (v a.1).re else (v a.1).im with hx
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv
    funext j
    have h1 := congrFun h0 (j, 0)
    have h2 := congrFun h0 (j, 1)
    simp only [hx, Pi.zero_apply] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  have hpos := hpd.dotProduct_mulVec_pos hx0
  rw [star_trivial, realify_quad] at hpos
  have hv' : (fun j => ((x (j, 0) : ℝ) : ℂ) + Complex.I * ((x (j, 1) : ℝ) : ℂ)) = v := by
    funext j
    simp only [hx]
    rw [mul_comm]
    simp
  rw [hv'] at hpos
  have him : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  exact Complex.pos_iff.mpr ⟨hpos, him.symm⟩

/-- The inverse of `(1/2) • realify H` for an invertible `H`. -/
private lemma realify_inv {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsUnit H.det) :
    ((1 / 2 : ℝ) • realify H)⁻¹ = (2 : ℝ) • realify H⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← realify_mul, Matrix.mul_nonsing_inv _ hH,
    realify_one]
  norm_num

/-! ### Positivity on the one-photon sector -/

/-- The quadratic form of a density on the span of the one-photon Fock vectors is real and nonnegative. -/
private lemma one_photon_form {n : ℕ} (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hX : IsDensity X) (w : Fin n → ℂ) :
    (∑ j, ∑ k, star (w j) * X (Pi.single j 1) (Pi.single k 1) * w k).im = 0 ∧
    0 ≤ (∑ j, ∑ k, star (w j) * X (Pi.single j 1) (Pi.single k 1) * w k).re := by
  have hinj : Function.Injective (fun j : Fin n => (Pi.single j 1 : Occupation (Fin n))) := by
    intro j k h
    by_contra hne
    have := congrFun h j
    simp [hne] at this
  set z : Occupation (Fin n) → ℂ := fun u => ∑ j, if u = Pi.single j 1 then w j else 0 with hz
  have hzval : ∀ k, z (Pi.single k 1) = w k := by
    intro k
    simp only [hz]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [if_neg]
      intro h
      exact hjk (hinj h).symm
    · simp
  have h := hX.2.1 (Finset.univ.image fun j : Fin n => (Pi.single j 1 : Occupation (Fin n))) z
  simp only [Finset.sum_image (fun a _ b _ hab => hinj hab), hzval] at h
  exact h

/-! ### The covariance matrix in interleaved coordinates -/

/-- The matrix `G = Σ + ½·1` in interleaved coordinates. -/
private def Gmat {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun a b => S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
    (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1) + if a = b then 1 / 2 else 0

/-- `ξᵀGξ = ½ ξᵀγξ + ½ |ξ|²` with `γ = 2Σ` the covariance of `GaussianAt`. -/
private lemma quad_Gmat {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (ξ : Fin n × Fin 2 → ℝ) :
    ξ ⬝ᵥ (Gmat S *ᵥ ξ) =
      varianceForm (fun a b => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ / 2 + (∑ a, ξ a ^ 2) / 2 := by
  unfold varianceForm
  simp only [dotProduct, Matrix.mulVec, Gmat]
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [mul_add, Finset.mul_sum, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · ring

/-- The complex matrix `C` with `Σ = ½ [[Re C, −Im C], [Im C, Re C]]`. -/
private def Cmat {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => ⟨2 * S (Sum.inl j) (Sum.inl k), 2 * S (Sum.inr j) (Sum.inl k)⟩

private lemma Cmat_hermitian {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hll : ∀ j k : Fin n, S (Sum.inl k) (Sum.inl j) = S (Sum.inl j) (Sum.inl k))
    (hrl : ∀ j k : Fin n, S (Sum.inr k) (Sum.inl j) = S (Sum.inl j) (Sum.inr k))
    (hqp : ∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) :
    (Cmat S).IsHermitian := by
  ext j k
  rw [Matrix.conjTranspose_apply]
  apply Complex.ext
  · simp [Cmat, hll j k]
  · simp [Cmat, hrl j k, hqp j k]

private lemma Cmat_blocks {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hqq : ∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k))
    (hqp : ∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) :
    S = (1 / 2 : ℝ) • Matrix.fromBlocks ((Cmat S).map Complex.re) (-((Cmat S).map Complex.im))
      ((Cmat S).map Complex.im) ((Cmat S).map Complex.re) := by
  ext a b
  rcases a with j | j <;> rcases b with k | k
  · simp [Cmat]
  · simp [Cmat, hqp j k]
  · simp [Cmat]
  · simp [Cmat, hqq j k]

private lemma Gmat_eq {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hqq : ∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k))
    (hqp : ∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) :
    Gmat S = (1 / 2 : ℝ) • realify (Cmat S + 1) := by
  ext ⟨j, s⟩ ⟨k, r⟩
  fin_cases s <;> fin_cases r
  · show Gmat S (j, 0) (k, 0) = ((1 / 2 : ℝ) • realify (Cmat S + 1)) (j, 0) (k, 0)
    rw [Matrix.smul_apply, realify_00]
    by_cases h : j = k
    · simp [Gmat, Cmat, h]
      ring
    · simp [Gmat, Cmat, h]
  · show Gmat S (j, 0) (k, 1) = ((1 / 2 : ℝ) • realify (Cmat S + 1)) (j, 0) (k, 1)
    rw [Matrix.smul_apply, realify_01]
    by_cases h : j = k <;> simp [Gmat, Cmat, h, hqp]
  · show Gmat S (j, 1) (k, 0) = ((1 / 2 : ℝ) • realify (Cmat S + 1)) (j, 1) (k, 0)
    rw [Matrix.smul_apply, realify_10]
    by_cases h : j = k <;> simp [Gmat, Cmat, h]
  · show Gmat S (j, 1) (k, 1) = ((1 / 2 : ℝ) • realify (Cmat S + 1)) (j, 1) (k, 1)
    rw [Matrix.smul_apply, realify_11]
    by_cases h : j = k
    · simp [Gmat, Cmat, h, hqq]
      ring
    · simp [Gmat, Cmat, h, hqq]

/-! ### The statement -/

theorem solution {n : ℕ} (ρ : State (Occupation (Fin n))) (hρ : IsPassive ρ) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef ∧ (1 - R).PosDef ∧
      ρ.coefficients = fugacityCoeff R := by
  obtain ⟨μ, S, hG⟩ := hρ.1
  obtain ⟨hμ, hqq, hqp⟩ := passive_gauge_invariance ρ hρ μ S hG
  subst hμ
  have hGA : GaussianAt ρ.coefficients
      (fun a => (0 : Fin n ⊕ Fin n → ℝ) (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1))
      (fun a b => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) := hG
  obtain ⟨⟨-, hsymγ, -, -⟩, hchar⟩ := hGA
  -- symmetry of `S`
  have hsym : ∀ a b : Fin n × Fin 2,
      S (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1) (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1) =
        S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
          (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1) := by
    intro a b
    have h : 2 * S (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)
          (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1) =
        2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
          (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1) := Matrix.ext_iff.mpr hsymγ a b
    linarith
  have hll : ∀ j k : Fin n, S (Sum.inl k) (Sum.inl j) = S (Sum.inl j) (Sum.inl k) := fun j k => by
    simpa using hsym (j, 0) (k, 0)
  have hrl : ∀ j k : Fin n, S (Sum.inr k) (Sum.inl j) = S (Sum.inl j) (Sum.inr k) := fun j k => by
    simpa using hsym (j, 0) (k, 1)
  -- the complex structure: `Σ = ½ realify C` with `C` Hermitian
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin n) (Fin n) ℂ, C = Cmat S := ⟨_, rfl⟩
  have hCh : C.IsHermitian := hCdef ▸ Cmat_hermitian S hll hrl hqp
  have hS : S = (1 / 2 : ℝ) • Matrix.fromBlocks (C.map Complex.re) (-(C.map Complex.im))
      (C.map Complex.im) (C.map Complex.re) := hCdef ▸ Cmat_blocks S hqq hqp
  have hGm : Gmat S = (1 / 2 : ℝ) • realify (C + 1) := hCdef ▸ Gmat_eq S hqq hqp
  have hGsymm : (Gmat S).IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    simp only [Gmat]
    rw [hsym a b]
    congr 1
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab.symm]
    · rw [if_neg hab, if_neg (Ne.symm hab)]
  -- the characteristic function times the vacuum kernel is `exp(−½ ξᵀGξ)`
  have hχ : ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic ρ.coefficients ξ * ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) =
        ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ (Gmat S *ᵥ ξ))) : ℝ) : ℂ) := by
    intro ξ
    have hm : meanForm (fun a => (0 : Fin n ⊕ Fin n → ℝ)
        (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)) ξ = 0 := by
      simp [meanForm]
    rw [hchar ξ, quad_Gmat, hm, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨hGpd, hentries⟩ := analytic_core ρ.coefficients ρ.density.1 (Gmat S) hGsymm hχ
  -- `C + 1` is positive definite
  have hC1h : (C + 1).IsHermitian := hCh.add Matrix.isHermitian_one
  have hC1pd : (C + 1).PosDef := by
    apply posDef_of_realify _ hC1h
    have e : realify (C + 1) = (2 : ℝ) • Gmat S := by
      rw [hGm, smul_smul]
      norm_num
    rw [e]
    exact hGpd.smul (by norm_num)
  have hunit : IsUnit (C + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hC1pd.isUnit
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℂ, M = (C + 1)⁻¹ := ⟨_, rfl⟩
  have hMpd : M.PosDef := hM ▸ hC1pd.inv
  have hMh : M.IsHermitian := hMpd.isHermitian
  have hMC : M * (C + 1) = 1 := by rw [hM, Matrix.nonsing_inv_mul _ hunit]
  have hGinv : (Gmat S)⁻¹ = (2 : ℝ) • realify M := by
    rw [hGm, hM]
    exact realify_inv (C + 1) hunit
  -- the fugacity matrix `R = 1 − 2 (C + 1)⁻¹`
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin n) (Fin n) ℂ, R = 1 - (2 : ℂ) • M := ⟨_, rfl⟩
  have h1R : 1 - R = (2 : ℂ) • M := by
    rw [hR]
    abel
  have hRh : R.IsHermitian := by
    rw [hR]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hMh.eq]
    simp
  have hR1 : (1 - R).PosDef := by
    rw [h1R]
    exact hMpd.smul (by norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Real.sqrt ((2 * Real.pi) ^ (Fintype.card (Fin n × Fin 2)) /
      (Gmat S).det) := ⟨_, rfl⟩
  have hZpos : 0 < Z := by
    rw [hZ]
    exact Real.sqrt_pos.mpr (div_pos (by positivity) hGpd.det_pos)
  -- the one-photon block of `ρ` is a positive multiple of `R`
  have hRentry : ∀ j k : Fin n,
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ρ.coefficients (Pi.single j 1) (Pi.single k 1) =
        (Z : ℂ) * R j k := by
    intro j k
    have hMjk : M j k = star (M k j) := (hMh.apply j k).symm
    rw [hentries j k, hGinv, ← hZ, hR]
    simp only [Matrix.smul_apply, realify_00, realify_01, realify_10, realify_11, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, hMjk]
    congr 1
    apply Complex.ext
    · by_cases h : j = k <;> simp [h] <;> ring
    · by_cases h : j = k <;> simp [h] <;> ring
  -- positivity of `R` from the positivity of `ρ` on the one-photon sector
  have hRpsd : R.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hRh fun w => ?_
    obtain ⟨him, hre⟩ := one_photon_form ρ.coefficients ρ.density w
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Z / (2 * Real.pi) ^ n := ⟨_, rfl⟩
    have hcpos : 0 < c := by
      rw [hc]
      exact div_pos hZpos (by positivity)
    have hent : ∀ j k : Fin n,
        ρ.coefficients (Pi.single j 1) (Pi.single k 1) = (c : ℂ) * R j k := by
      intro j k
      have h2pi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ n).ne'
      have h := hRentry j k
      rw [hc, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h2pi, mul_comm]
      exact h
    have hsum : ∑ j, ∑ k, star (w j) * ρ.coefficients (Pi.single j 1) (Pi.single k 1) * w k =
        (c : ℂ) * (star w ⬝ᵥ (R *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hent]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum] at him hre
    rw [Complex.re_ofReal_mul] at hre
    rw [Complex.im_ofReal_mul] at him
    refine Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hre hcpos, ?_⟩
    rcases mul_eq_zero.mp him with h | h
    · exact absurd h hcpos.ne'
    · exact h.symm
  -- the Cayley transform of `R` is `C`
  have hCayley : (1 + R) * (1 - R)⁻¹ = C := by
    have hinv : (1 - R)⁻¹ = (1 / 2 : ℂ) • (C + 1) := by
      apply Matrix.inv_eq_right_inv
      rw [h1R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMC]
      norm_num
    have h1 : 1 + R = (2 : ℂ) • (1 - M) := by
      rw [hR, smul_sub, two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)]
      abel
    rw [hinv, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.one_mul, hMC]
    norm_num
  -- identification through the characteristic function
  obtain ⟨ρR, hρR, hGR⟩ := fugacity_isGaussianState R hRpsd hR1
  rw [hCayley, ← hS] at hGR
  have hGAR : GaussianAt ρR.coefficients
      (fun a => (0 : Fin n ⊕ Fin n → ℝ) (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1))
      (fun a b => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) := hGR
  refine ⟨R, hRpsd, hR1, ?_⟩
  rw [← hρR]
  apply state_ext_characteristic
  intro ξ
  rw [hchar ξ, hGAR.2 ξ]
