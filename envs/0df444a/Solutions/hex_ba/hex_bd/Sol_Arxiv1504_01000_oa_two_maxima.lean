-- Prove2me | solution 1 for Arxiv1504_01000.oa_two_maxima
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T21:01:38.138156+00:00
-- url     : https://prove2.me/submissions/e8825036-1ee3-4794-b384-c8f6842fd1a0

import Mathlib
import Definitions.hex_5b.hex_17.Def_Arxiv1504_01000_Basic

open MeasureTheory Filter Topology Arxiv1504_01000
open scoped ComplexOrder

private lemma U3_mul_neg (θ : ℝ) : U3 θ * U3 (-θ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U3, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]
  · ring_nf; exact Complex.cos_sq_add_sin_sq _
  · ring
  · ring
  · ring_nf; exact Complex.sin_sq_add_cos_sq _

private lemma U3_inv (θ : ℝ) : (U3 θ)⁻¹ = U3 (-θ) :=
  Matrix.inv_eq_right_inv (U3_mul_neg θ)

private lemma sigmaSq_one_formula (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 1 θ =
      Real.cos (2 * θ) ^ 2 * (T 1 1).re + Real.sin (2 * θ) ^ 2 * (T 2 2).re +
        2 * Real.cos (2 * θ) * Real.sin (2 * θ) * (T 1 2).re := by
  have h21 : (T 2 1).re = (T 1 2).re := by
    have h : star (T 1 2) = T 2 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT 2) 1
    rw [← h, Complex.star_def, Complex.conj_re]
  unfold sigmaSq rotT
  rw [U3_inv]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, U3,
    Real.cos_neg, Real.sin_neg, h21, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

private lemma sigmaSq_two_formula (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 2 θ =
      Real.sin (2 * θ) ^ 2 * (T 1 1).re + Real.cos (2 * θ) ^ 2 * (T 2 2).re -
        2 * Real.cos (2 * θ) * Real.sin (2 * θ) * (T 1 2).re := by
  have h21 : (T 2 1).re = (T 1 2).re := by
    have h : star (T 1 2) = T 2 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT 2) 1
    rw [← h, Complex.star_def, Complex.conj_re]
  unfold sigmaSq rotT
  rw [U3_inv]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, U3,
    Real.cos_neg, Real.sin_neg, h21, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

private lemma sigmaSq_one_pos (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) (θ : ℝ) :
    0 < sigmaSq T 1 θ := by
  let v : Fin 3 → ℂ := ![0, (Real.cos (2 * θ) : ℂ), (Real.sin (2 * θ) : ℂ)]
  have hv : v ≠ 0 := by
    intro h0
    have hc : Real.cos (2 * θ) = 0 := by
      have h1 : v 1 = 0 := congr_fun h0 1
      dsimp only [v, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have hs : Real.sin (2 * θ) = 0 := by
      have h2 : v 2 = 0 := congr_fun h0 2
      dsimp only [v, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
      exact Complex.ofReal_eq_zero.mp h2
    have hcs := Real.cos_sq_add_sin_sq (2 * θ)
    rw [hc, hs] at hcs
    norm_num at hcs
  have hpos := hT.dotProduct_mulVec_pos hv
  rw [Complex.lt_def] at hpos
  have hre : (star v ⬝ᵥ T.mulVec v).re = sigmaSq T 1 θ := by
    have h21 : (T 2 1).re = (T 1 2).re := by
      have h : star (T 1 2) = T 2 1 := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT.isHermitian 2) 1
      rw [← h, Complex.star_def, Complex.conj_re]
    rw [sigmaSq_one_formula T hT.isHermitian θ]
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h21,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  simpa [hre] using hpos.1

private lemma sigmaSq_sinusoid (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 2 θ = ((T 1 1).re + (T 2 2).re) / 2 +
      (((T 2 2).re - (T 1 1).re) / 2 * Real.cos (4 * θ) - (T 1 2).re * Real.sin (4 * θ)) ∧
    sigmaSq T 1 θ = ((T 1 1).re + (T 2 2).re) / 2 -
      (((T 2 2).re - (T 1 1).re) / 2 * Real.cos (4 * θ) - (T 1 2).re * Real.sin (4 * θ)) := by
  have h4c : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    have h : 4 * θ = 2 * (2 * θ) := by ring
    rw [h, Real.cos_two_mul]
  have h4s : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    have h : 4 * θ = 2 * (2 * θ) := by ring
    rw [h, Real.sin_two_mul]
  have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (2 * θ)]
  constructor
  · rw [sigmaSq_two_formula T hT θ, h4c, h4s, hs2]; ring
  · rw [sigmaSq_one_formula T hT θ, h4c, h4s, hs2]; ring

private lemma hellingerGamma_lt_of_lt_le {u₀ u₁ u₂ L : ℝ}
    (hL : 0 < L) (hu₁ : 0 < u₁) (h12 : u₁ < u₂) (h20 : u₂ ≤ u₀) :
    hellingerGamma u₀ u₂ L < hellingerGamma u₀ u₁ L := by
  have hu₀ : 0 < u₀ := lt_of_lt_of_le (hu₁.trans h12) h20
  have hu₂ : 0 < u₂ := hu₁.trans h12
  simp only [hellingerGamma]
  have hg1_pos : 0 < 2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁) := by positivity
  have hg2_pos : 0 < 2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂) := by positivity
  have hg_lt : 2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁) < 2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂) := by
    have hsq : (2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁)) ^ 2 <
        (2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hu₀ hu₁).le, Real.sq_sqrt (mul_pos hu₀ hu₂).le,
        div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
      have hprod : 0 < u₀ ^ 2 - u₁ * u₂ := by nlinarith
      have hdiff : 0 < u₂ - u₁ := sub_pos.mpr h12
      have hfac : 2 ^ 2 * (u₀ * u₂) * (u₀ + u₁) ^ 2 - 2 ^ 2 * (u₀ * u₁) * (u₀ + u₂) ^ 2 =
          4 * u₀ * (u₂ - u₁) * (u₀ ^ 2 - u₁ * u₂) := by ring
      have hpos : 0 < 4 * u₀ * (u₂ - u₁) * (u₀ ^ 2 - u₁ * u₂) := by positivity
      linarith
    nlinarith
  have hpow := Real.rpow_lt_rpow hg1_pos.le hg_lt hL
  linarith

private lemma hellingerGamma_lt_of_le_lt {u₀ u₁ u₂ L : ℝ}
    (hL : 0 < L) (hu₀ : 0 < u₀) (h01 : u₀ ≤ u₁) (h12 : u₁ < u₂) :
    hellingerGamma u₀ u₁ L < hellingerGamma u₀ u₂ L := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₀ h01
  have hu₂ : 0 < u₂ := hu₁.trans h12
  simp only [hellingerGamma]
  have hg1_pos : 0 < 2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁) := by positivity
  have hg2_pos : 0 < 2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂) := by positivity
  have hg_lt : 2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂) < 2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁) := by
    have hsq : (2 * Real.sqrt (u₀ * u₂) / (u₀ + u₂)) ^ 2 <
        (2 * Real.sqrt (u₀ * u₁) / (u₀ + u₁)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hu₀ hu₁).le, Real.sq_sqrt (mul_pos hu₀ hu₂).le,
        div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
      have hprod : 0 < u₁ * u₂ - u₀ ^ 2 := by nlinarith
      have hdiff : 0 < u₂ - u₁ := sub_pos.mpr h12
      have hfac : 2 ^ 2 * (u₀ * u₁) * (u₀ + u₂) ^ 2 - 2 ^ 2 * (u₀ * u₂) * (u₀ + u₁) ^ 2 =
          4 * u₀ * (u₂ - u₁) * (u₁ * u₂ - u₀ ^ 2) := by ring
      have hpos : 0 < 4 * u₀ * (u₂ - u₁) * (u₁ * u₂ - u₀ ^ 2) := by positivity
      linarith
    nlinarith
  have hpow := Real.rpow_lt_rpow hg2_pos.le hg_lt hL
  linarith

private lemma hellingerGamma_le_of_le_le {u₀ u₁ u₂ L : ℝ}
    (hL : 0 < L) (hu₁ : 0 < u₁) (h12 : u₁ ≤ u₂) (h20 : u₂ ≤ u₀) :
    hellingerGamma u₀ u₂ L ≤ hellingerGamma u₀ u₁ L := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hellingerGamma_lt_of_lt_le hL hu₁ hlt h20).le

private lemma hellingerGamma_le_of_le_le' {u₀ u₁ u₂ L : ℝ}
    (hL : 0 < L) (hu₀ : 0 < u₀) (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) :
    hellingerGamma u₀ u₁ L ≤ hellingerGamma u₀ u₂ L := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hellingerGamma_lt_of_le_lt hL hu₀ h01 hlt).le

private lemma cos_eq_one_of_abs_lt_two_pi {u : ℝ} (hlo : -(2 * Real.pi) < u)
    (hhi : u < 2 * Real.pi) (hc : Real.cos u = 1) : u = 0 := by
  by_contra hne
  have habs_pos : 0 < |u| := abs_pos.mpr hne
  have habs_lt : |u| < 2 * Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
  have hca : Real.cos |u| = 1 := by
    rcases le_or_gt 0 u with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]; exact hc
  rcases le_or_gt |u| Real.pi with hle | hgt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨habs_pos.le, hle⟩ habs_pos
    rw [Real.cos_zero, hca] at hlt
    exact lt_irrefl _ hlt
  · have hv_pos : 0 < 2 * Real.pi - |u| := by linarith
    have hv_le : 2 * Real.pi - |u| ≤ Real.pi := by linarith
    have hcv : Real.cos (2 * Real.pi - |u|) = 1 := by
      rw [Real.cos_two_pi_sub, hca]
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv_pos.le, hv_le⟩ hv_pos
    rw [Real.cos_zero, hcv] at hlt
    exact lt_irrefl _ hlt

private lemma cos_eq_neg_one_of_abs_lt_two_pi {u : ℝ} (hlo : -(2 * Real.pi) < u)
    (hhi : u < 2 * Real.pi) (hc : Real.cos u = -1) : u = Real.pi ∨ u = -Real.pi := by
  rcases le_or_gt 0 u with h | h
  · left
    have h0 := cos_eq_one_of_abs_lt_two_pi (u := u - Real.pi) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by rw [Real.cos_sub_pi, hc]; ring)
    linarith
  · right
    have h0 := cos_eq_one_of_abs_lt_two_pi (u := u + Real.pi) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by rw [Real.cos_add_pi, hc]; ring)
    linarith

theorem solution (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) (L : ℝ) (hL : 0 < L)
    (hRe : (T 1 2).re ≠ 0) :
    (∃ φ₃ ∈ oaRange, IsMaxOn (dH T L 2) oaRange φ₃) ∧
    (∃ φ₂ ∈ oaRange, IsMaxOn (dH T L 1) oaRange φ₂) ∧
    ∃ φ ∈ oaRange,
      (∀ ψ ∈ ({φ, φ + Real.pi / 4, φ - Real.pi / 4} : Set ℝ),
        IsLocalMax (dH T L 2) ψ ∧ IsLocalMax (dH T L 1) ψ) ∧
      (∀ θ ∈ oaRange, (IsMaxOn (dH T L 2) oaRange θ ∨ IsMaxOn (dH T L 1) oaRange θ) →
        θ = φ ∨ θ = φ + Real.pi / 4 ∨ θ = φ - Real.pi / 4) := by
  set S : ℝ := ((T 1 1).re + (T 2 2).re) / 2
  set a : ℝ := ((T 2 2).re - (T 1 1).re) / 2
  set b : ℝ := (T 1 2).re
  set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_pos : 0 < R := by
    refine Real.sqrt_pos.mpr ?_
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hRe
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  have ha_lt_R : |a| < R := by
    have hsq : a ^ 2 < R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hRe
      linarith
    exact abs_lt_of_sq_lt_sq hsq hR_pos.le
  have ha_bounds : -R < a ∧ a < R := abs_lt.mp ha_lt_R
  let z : ℂ := ⟨a, -b⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have him : z.im = 0 := by simp [h0]
    simp [z] at him
    exact hRe him
  have hz_norm : ‖z‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simp [R, sq]
  set γ : ℝ := z.arg
  have hcosγ : a = R * Real.cos γ := by
    have h := Complex.cos_arg hz_ne
    rw [hz_norm] at h
    simp only [z, γ] at h ⊢
    field_simp [hR_pos.ne'] at h ⊢
    linarith
  have hsinγ : -b = R * Real.sin γ := by
    have h := Complex.sin_arg z
    rw [hz_norm] at h
    simp only [z, γ] at h ⊢
    field_simp [hR_pos.ne'] at h ⊢
    linarith
  have hγ_lo : -Real.pi < γ := Complex.neg_pi_lt_arg z
  have hγ_le : γ ≤ Real.pi := Complex.arg_le_pi z
  have hγ_ne_pi : γ ≠ Real.pi := by
    intro hpi
    rw [hpi, Real.sin_pi, mul_zero] at hsinγ
    exact hRe (by linarith)
  have hγ_hi : γ < Real.pi := lt_of_le_of_ne hγ_le hγ_ne_pi
  have hγ_ne_zero : γ ≠ 0 := by
    intro h0
    rw [h0, Real.sin_zero, mul_zero] at hsinγ
    exact hRe (by linarith)
  have hsigma2 : ∀ θ : ℝ, sigmaSq T 2 θ = S + R * Real.cos (4 * θ - γ) := by
    intro θ
    rw [(sigmaSq_sinusoid T hT.isHermitian θ).1, Real.cos_sub]
    have h1 : a * Real.cos (4 * θ) - b * Real.sin (4 * θ) =
        R * (Real.cos (4 * θ) * Real.cos γ + Real.sin (4 * θ) * Real.sin γ) := by
      have : -b * Real.sin (4 * θ) = R * Real.sin γ * Real.sin (4 * θ) := by rw [hsinγ]
      have : a * Real.cos (4 * θ) = R * Real.cos γ * Real.cos (4 * θ) := by rw [hcosγ]
      linarith
    simpa [S, a, b] using congr_arg (S + ·) h1
  have hsigma1 : ∀ θ : ℝ, sigmaSq T 1 θ = S - R * Real.cos (4 * θ - γ) := by
    intro θ
    rw [(sigmaSq_sinusoid T hT.isHermitian θ).2, Real.cos_sub]
    have h1 : a * Real.cos (4 * θ) - b * Real.sin (4 * θ) =
        R * (Real.cos (4 * θ) * Real.cos γ + Real.sin (4 * θ) * Real.sin γ) := by
      have : -b * Real.sin (4 * θ) = R * Real.sin γ * Real.sin (4 * θ) := by rw [hsinγ]
      have : a * Real.cos (4 * θ) = R * Real.cos γ * Real.cos (4 * θ) := by rw [hcosγ]
      linarith
    simpa [S, a, b] using congr_arg (S - ·) h1
  have hT22 : (T 2 2).re = S + a := by simp only [S, a]; ring
  have hT11 : (T 1 1).re = S - a := by simp only [S, a]; ring
  set φp : ℝ := γ / 4
  have hφp_mem : φp ∈ oaRange := by
    dsimp only [φp]
    constructor <;> linarith
  have hφp_cos : Real.cos (4 * φp - γ) = 1 := by
    have : 4 * φp - γ = 0 := by simp [φp]; ring
    rw [this, Real.cos_zero]
  set φm : ℝ := if 0 < γ then φp - Real.pi / 4 else φp + Real.pi / 4
  have hφm_mem : φm ∈ oaRange := by
    dsimp only [φm, φp]
    split_ifs with h
    · constructor <;> linarith
    · have hlt : γ < 0 := lt_of_le_of_ne (not_lt.mp h) hγ_ne_zero
      constructor <;> linarith
  have hφm_cos : Real.cos (4 * φm - γ) = -1 := by
    dsimp only [φm, φp]
    split_ifs with h
    · have : 4 * (γ / 4 - Real.pi / 4) - γ = -Real.pi := by ring
      rw [this, Real.cos_neg, Real.cos_pi]
    · have : 4 * (γ / 4 + Real.pi / 4) - γ = Real.pi := by ring
      rw [this, Real.cos_pi]
  have hSR_pos : 0 < S - R := by
    have h := sigmaSq_one_pos T hT φp
    rw [hsigma1 φp, hφp_cos, mul_one] at h
    exact h
  have hT11_pos : 0 < (T 1 1).re := by linarith
  have hT22_pos : 0 < (T 2 2).re := by linarith
  have hsigma2_bounds : ∀ θ : ℝ, S - R ≤ sigmaSq T 2 θ ∧ sigmaSq T 2 θ ≤ S + R := by
    intro θ
    rw [hsigma2 θ]
    have hc := Real.neg_one_le_cos (4 * θ - γ)
    have hc' := Real.cos_le_one (4 * θ - γ)
    constructor <;> nlinarith
  have hsigma1_bounds : ∀ θ : ℝ, S - R ≤ sigmaSq T 1 θ ∧ sigmaSq T 1 θ ≤ S + R := by
    intro θ
    rw [hsigma1 θ]
    have hc := Real.neg_one_le_cos (4 * θ - γ)
    have hc' := Real.cos_le_one (4 * θ - γ)
    constructor <;> nlinarith
  have hdH2_le_max : ∀ θ : ℝ, dH T L 2 θ ≤ max (dH T L 2 φm) (dH T L 2 φp) := by
    intro θ
    have h2m : sigmaSq T 2 φm = S - R := by rw [hsigma2 φm, hφm_cos]; ring
    have h2p : sigmaSq T 2 φp = S + R := by rw [hsigma2 φp, hφp_cos]; ring
    rcases le_total (sigmaSq T 2 θ) (T 2 2).re with hle | hge
    · refine le_trans ?_ (le_max_left _ _)
      simp only [dH, h2m]
      exact hellingerGamma_le_of_le_le hL hSR_pos (hsigma2_bounds θ).1 hle
    · refine le_trans ?_ (le_max_right _ _)
      simp only [dH, h2p]
      exact hellingerGamma_le_of_le_le' hL hT22_pos hge (hsigma2_bounds θ).2
  have hdH1_le_max : ∀ θ : ℝ, dH T L 1 θ ≤ max (dH T L 1 φm) (dH T L 1 φp) := by
    intro θ
    have h1m : sigmaSq T 1 φm = S + R := by rw [hsigma1 φm, hφm_cos]; ring
    have h1p : sigmaSq T 1 φp = S - R := by rw [hsigma1 φp, hφp_cos]; ring
    rcases le_total (sigmaSq T 1 θ) (T 1 1).re with hle | hge
    · refine le_trans ?_ (le_max_right _ _)
      simp only [dH, h1p]
      exact hellingerGamma_le_of_le_le hL hSR_pos (hsigma1_bounds θ).1 hle
    · refine le_trans ?_ (le_max_left _ _)
      simp only [dH, h1m]
      exact hellingerGamma_le_of_le_le' hL hT11_pos hge (hsigma1_bounds θ).2
  have hex3 : ∃ φ₃ ∈ oaRange, IsMaxOn (dH T L 2) oaRange φ₃ := by
    rcases le_total (dH T L 2 φm) (dH T L 2 φp) with h | h
    · refine ⟨φp, hφp_mem, fun θ _ => ?_⟩
      simpa [max_eq_right h] using hdH2_le_max θ
    · refine ⟨φm, hφm_mem, fun θ _ => ?_⟩
      simpa [max_eq_left h] using hdH2_le_max θ
  have hex2 : ∃ φ₂ ∈ oaRange, IsMaxOn (dH T L 1) oaRange φ₂ := by
    rcases le_total (dH T L 1 φm) (dH T L 1 φp) with h | h
    · refine ⟨φp, hφp_mem, fun θ _ => ?_⟩
      simpa [max_eq_right h] using hdH1_le_max θ
    · refine ⟨φm, hφm_mem, fun θ _ => ?_⟩
      simpa [max_eq_left h] using hdH1_le_max θ
  have hcont2 : Continuous (sigmaSq T 2) := by
    have : sigmaSq T 2 = fun θ => S + R * Real.cos (4 * θ - γ) := funext hsigma2
    rw [this]; fun_prop
  have hcont1 : Continuous (sigmaSq T 1) := by
    have : sigmaSq T 1 = fun θ => S - R * Real.cos (4 * θ - γ) := funext hsigma1
    rw [this]; fun_prop
  have hloc_of_cos_one : ∀ ψ : ℝ, Real.cos (4 * ψ - γ) = 1 →
      IsLocalMax (dH T L 2) ψ ∧ IsLocalMax (dH T L 1) ψ := by
    intro ψ hc
    have h2ψ : sigmaSq T 2 ψ = S + R := by rw [hsigma2 ψ, hc]; ring
    have h1ψ : sigmaSq T 1 ψ = S - R := by rw [hsigma1 ψ, hc]; ring
    constructor
    · have hnhds : {θ : ℝ | (T 2 2).re < sigmaSq T 2 θ} ∈ 𝓝 ψ := by
        refine (isOpen_lt continuous_const hcont2).mem_nhds ?_
        rw [Set.mem_ofPred_eq, h2ψ, hT22]
        linarith
      filter_upwards [hnhds] with θ hθ
      simp only [dH, h2ψ]
      exact hellingerGamma_le_of_le_le' hL hT22_pos (le_of_lt hθ) (hsigma2_bounds θ).2
    · have hnhds : {θ : ℝ | sigmaSq T 1 θ < (T 1 1).re} ∈ 𝓝 ψ := by
        refine (isOpen_lt hcont1 continuous_const).mem_nhds ?_
        rw [Set.mem_ofPred_eq, h1ψ, hT11]
        linarith
      filter_upwards [hnhds] with θ hθ
      simp only [dH, h1ψ]
      exact hellingerGamma_le_of_le_le hL hSR_pos (hsigma1_bounds θ).1 (le_of_lt hθ)
  have hloc_of_cos_neg_one : ∀ ψ : ℝ, Real.cos (4 * ψ - γ) = -1 →
      IsLocalMax (dH T L 2) ψ ∧ IsLocalMax (dH T L 1) ψ := by
    intro ψ hc
    have h2ψ : sigmaSq T 2 ψ = S - R := by rw [hsigma2 ψ, hc]; ring
    have h1ψ : sigmaSq T 1 ψ = S + R := by rw [hsigma1 ψ, hc]; ring
    constructor
    · have hnhds : {θ : ℝ | sigmaSq T 2 θ < (T 2 2).re} ∈ 𝓝 ψ := by
        refine (isOpen_lt hcont2 continuous_const).mem_nhds ?_
        rw [Set.mem_ofPred_eq, h2ψ, hT22]
        linarith
      filter_upwards [hnhds] with θ hθ
      simp only [dH, h2ψ]
      exact hellingerGamma_le_of_le_le hL hSR_pos (hsigma2_bounds θ).1 (le_of_lt hθ)
    · have hnhds : {θ : ℝ | (T 1 1).re < sigmaSq T 1 θ} ∈ 𝓝 ψ := by
        refine (isOpen_lt continuous_const hcont1).mem_nhds ?_
        rw [Set.mem_ofPred_eq, h1ψ, hT11]
        linarith
      filter_upwards [hnhds] with θ hθ
      simp only [dH, h1ψ]
      exact hellingerGamma_le_of_le_le' hL hT11_pos (le_of_lt hθ) (hsigma1_bounds θ).2
  refine ⟨hex3, hex2, φp, hφp_mem, ?_, ?_⟩
  · intro ψ hψ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact hloc_of_cos_one φp hφp_cos
    · refine hloc_of_cos_neg_one (φp + Real.pi / 4) ?_
      have : 4 * (φp + Real.pi / 4) - γ = Real.pi := by simp [φp]; ring
      rw [this, Real.cos_pi]
    · refine hloc_of_cos_neg_one (φp - Real.pi / 4) ?_
      have : 4 * (φp - Real.pi / 4) - γ = -Real.pi := by simp [φp]; ring
      rw [this, Real.cos_neg, Real.cos_pi]
  · intro θ hθ hmax
    have hcos_ext : Real.cos (4 * θ - γ) = 1 ∨ Real.cos (4 * θ - γ) = -1 := by
      by_contra hne
      push Not at hne
      have hc_gt : -1 < Real.cos (4 * θ - γ) :=
        lt_of_le_of_ne (Real.neg_one_le_cos _) (Ne.symm hne.2)
      have hc_lt : Real.cos (4 * θ - γ) < 1 :=
        lt_of_le_of_ne (Real.cos_le_one _) hne.1
      rcases hmax with hmax2 | hmax1
      · have h2m : sigmaSq T 2 φm = S - R := by rw [hsigma2 φm, hφm_cos]; ring
        have h2p : sigmaSq T 2 φp = S + R := by rw [hsigma2 φp, hφp_cos]; ring
        have hs_gt : S - R < sigmaSq T 2 θ := by rw [hsigma2 θ]; nlinarith
        have hs_lt : sigmaSq T 2 θ < S + R := by rw [hsigma2 θ]; nlinarith
        rcases le_total (sigmaSq T 2 θ) (T 2 2).re with hle | hge
        · have hlt : dH T L 2 θ < dH T L 2 φm := by
            simp only [dH, h2m]
            exact hellingerGamma_lt_of_lt_le hL hSR_pos hs_gt hle
          exact not_lt_of_ge (hmax2 hφm_mem) hlt
        · have hlt : dH T L 2 θ < dH T L 2 φp := by
            simp only [dH, h2p]
            exact hellingerGamma_lt_of_le_lt hL hT22_pos hge hs_lt
          exact not_lt_of_ge (hmax2 hφp_mem) hlt
      · have h1m : sigmaSq T 1 φm = S + R := by rw [hsigma1 φm, hφm_cos]; ring
        have h1p : sigmaSq T 1 φp = S - R := by rw [hsigma1 φp, hφp_cos]; ring
        have hs_gt : S - R < sigmaSq T 1 θ := by rw [hsigma1 θ]; nlinarith
        have hs_lt : sigmaSq T 1 θ < S + R := by rw [hsigma1 θ]; nlinarith
        rcases le_total (sigmaSq T 1 θ) (T 1 1).re with hle | hge
        · have hlt : dH T L 1 θ < dH T L 1 φp := by
            simp only [dH, h1p]
            exact hellingerGamma_lt_of_lt_le hL hSR_pos hs_gt hle
          exact not_lt_of_ge (hmax1 hφp_mem) hlt
        · have hlt : dH T L 1 θ < dH T L 1 φm := by
            simp only [dH, h1m]
            exact hellingerGamma_lt_of_le_lt hL hT11_pos hge hs_lt
          exact not_lt_of_ge (hmax1 hφm_mem) hlt
    have hu_lo : -(2 * Real.pi) < 4 * θ - γ := by linarith [hθ.1]
    have hu_hi : 4 * θ - γ < 2 * Real.pi := by linarith [hθ.2]
    rcases hcos_ext with h1 | hm1
    · left
      have h0 := cos_eq_one_of_abs_lt_two_pi hu_lo hu_hi h1
      simp only [φp]; linarith
    · rcases cos_eq_neg_one_of_abs_lt_two_pi hu_lo hu_hi hm1 with hpi | hnpi
      · right; left; simp only [φp]; linarith
      · right; right; simp only [φp]; linarith
