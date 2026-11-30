-- Prove2me | solution 1 for exists_helmholtz_potential
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:54:56.112485+00:00
-- url     : https://prove2.me/submissions/a976bb61-e41b-4155-be3c-09787070f7da

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_7a.hex_c6.Thm_fourier_lincomb
public import Theorems.hex_1c.hex_93.Thm_norm_clm_le_one_I
public import Theorems.hex_28.hex_6f.Thm_integrable_memLp_of_le
public import Theorems.hex_67.hex_59.Thm_memLp_two_fourier
public import Theorems.hex_93.hex_42.Thm_fderiv_fourier_apply
public import Theorems.hex_e0.hex_ce.Thm_laplacian_fourier
public import Theorems.hex_59.hex_87.Thm_helmSymb_mul_helmDiv
public import Theorems.hex_4d.hex_98.Thm_norm_helmDiv_le
public import Theorems.hex_ac.hex_7f.Thm_measurable_helmDiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → 𝓕 G ξ = 0) :
    ∃ w : ℂ → ℂ, ContDiff ℝ 2 w ∧
      (∀ z, Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z = -G z) ∧
      MemLp w 2 ∧ MemLp (fderiv ℝ w) 2 := by
  obtain ⟨Gs, hGs⟩ : ∃ Gs : 𝓢(ℂ, ℂ), Gs = hGc.toSchwartzMap hG := ⟨_, rfl⟩
  have hGs_apply : ∀ x, Gs x = G x := fun x => by rw [hGs]; rfl
  obtain ⟨Fs, hFs⟩ : ∃ Fs : 𝓢(ℂ, ℂ), Fs = 𝓕⁻ Gs := ⟨_, rfl⟩
  have hFcoe : ∀ ξ, Fs ξ = 𝓕 G (-ξ) := fun ξ => by
    have : (Gs : ℂ → ℂ) = G := funext hGs_apply
    rw [hFs, SchwartzMap.fourierInv_coe, this, Real.fourierInv_eq_fourier_neg]
  have hFvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → Fs ξ = 0 := fun ξ h => by
    rw [hFcoe]; exact hvan _ (by rwa [norm_neg])
  have hFG : ∀ z, 𝓕 (Fs : ℂ → ℂ) z = G z := fun z => by
    rw [← SchwartzMap.fourier_coe, hFs, FourierInvPair.fourier_fourierInv_eq, hGs_apply]
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = helmDiv k Fs := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := norm_helmDiv_le hk Fs hFvan
  rw [← hH] at hC
  have hHm : Measurable H := hH ▸ measurable_helmDiv Fs.continuous
  have hpow : ∀ n : ℕ, n ≤ 2 → ∀ ξ : ℂ, ‖ξ‖ ^ n * ‖H ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-3 : ℝ) := by
    intro n hn ξ
    have h0 : 0 < 1 + ‖ξ‖ := by positivity
    have h1 : ‖ξ‖ ^ n ≤ (1 + ‖ξ‖) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc ‖ξ‖ ^ n ≤ (1 + ‖ξ‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
        _ ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hn
    have hC0 : 0 ≤ C := le_trans (by positivity) ((hC 0).trans (le_of_eq (by simp)))
    calc ‖ξ‖ ^ n * ‖H ξ‖ ≤ (1 + ‖ξ‖) ^ (2 : ℝ) * (C * (1 + ‖ξ‖) ^ (-5 : ℝ)) := by
          gcongr; exact hC ξ
      _ = C * (1 + ‖ξ‖) ^ (-3 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add h0]; norm_num
  have hint3 : Integrable (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-3 : ℝ)) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  have hint : ∀ n : ℕ, n ≤ 2 → Integrable fun ξ : ℂ => ‖ξ‖ ^ n * ‖H ξ‖ := fun n hn =>
    Integrable.mono' (hint3.const_mul C) (by fun_prop) (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpow n hn ξ)
  have hH0 := integrable_memLp_of_le hHm.aestronglyMeasurable (D := C)
    (fun ξ => by simpa using hpow 0 (by norm_num) ξ)
  obtain ⟨K, hKdef⟩ : ∃ K : ℂ → ℂ → ℂ,
      K = fun v ξ => (-(2 * π * I) * (⟪ξ, v⟫_ℝ : ℂ)) * H ξ := ⟨_, rfl⟩
  have hK : ∀ v : ℂ, ‖v‖ = 1 → Integrable (K v) ∧ MemLp (K v) 2 := by
    intro v hv
    refine integrable_memLp_of_le (by rw [hKdef]; fun_prop) (D := 2 * π * C) fun ξ => ?_
    have h1 := hpow 1 (by norm_num) ξ
    rw [pow_one] at h1
    have h2 : |⟪ξ, v⟫_ℝ| ≤ ‖ξ‖ := by
      have := abs_real_inner_le_norm ξ v; rwa [hv, mul_one] at this
    rw [hKdef]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_ofNat, abs_of_pos Real.pi_pos]
    calc 2 * π * |⟪ξ, v⟫_ℝ| * ‖H ξ‖ ≤ 2 * π * (‖ξ‖ * ‖H ξ‖) := by
          rw [mul_assoc]; gcongr
      _ ≤ 2 * π * C * (1 + ‖ξ‖) ^ (-3 : ℝ) := by rw [mul_assoc (2 * π)]; gcongr
  have hcd : ContDiff ℝ 2 (𝓕 H) := Real.contDiff_fourier (N := 2) (fun n hn => hint n (by exact_mod_cast hn))
  refine ⟨𝓕 H, hcd, fun z => ?_, memLp_two_fourier hH0.1 hH0.2, ?_⟩
  · rw [laplacian_fourier hHm.aestronglyMeasurable hint z]
    have hcH : Integrable fun ξ : ℂ => ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * H ξ :=
      Integrable.mono' ((hint 2 le_rfl).const_mul (4 * π ^ 2)) (by fun_prop)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity), mul_assoc])
    have e1 := fourier_lincomb hcH hH0.1 1 ((k : ℂ) ^ 2) z
    have e2 := fourier_lincomb (Fs.integrable (μ := volume)) (Fs.integrable (μ := volume)) (-1) 0 z
    have hfun : (fun ξ => 1 * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * H ξ) + (k : ℂ) ^ 2 * H ξ) =
        fun ξ => -1 * Fs ξ + 0 * Fs ξ := by
      funext ξ
      have := helmSymb_mul_helmDiv hk hFvan ξ
      rw [← hH, helmSymb] at this
      rw [← this]; push_cast; ring
    rw [hfun, e2, hFG] at e1
    linear_combination -e1
  · have h1 := hK 1 (by simp)
    have hI := hK I (by simp)
    have hm1 := memLp_two_fourier h1.1 h1.2
    have hmI := memLp_two_fourier hI.1 hI.2
    have hH1 : Integrable fun ξ : ℂ => ‖ξ‖ * ‖H ξ‖ := by simpa using hint 1 (by norm_num)
    refine MemLp.of_le (hm1.norm.add hmI.norm)
      ((hcd.continuous_fderiv (by norm_num)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    refine (norm_clm_le_one_I _).trans ?_
    rw [fderiv_fourier_apply hH0.1 hH1 z 1, fderiv_fourier_apply hH0.1 hH1 z I, hKdef]
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact le_abs_self _
