-- Prove2me | solution 1 for memLp_two_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:25.347812+00:00
-- url     : https://prove2.me/submissions/5eb99ba8-9524-4907-86d6-aea0908fa000

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_21.hex_e4.Thm_integral_fourier_mul_schwartz
public import Theorems.hex_b7.hex_79.Thm_inner_fourier_aux
public import Theorems.hex_a1.hex_f7.Thm_conj_fourierInv_of_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {K : ℂ → ℂ} (hK : Integrable K) (hK2 : MemLp K 2) :
    MemLp (𝓕 K) 2 := by
  obtain ⟨u, hu⟩ : ∃ u : Lp ℂ 2 (volume : Measure ℂ), u = 𝓕 (hK2.toLp K) := ⟨_, rfl⟩
  have hcont : Continuous (𝓕 K) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℂ) Real.continuous_fourierChar
      continuous_inner hK
  have hae : 𝓕 K =ᵐ[volume] (u : ℂ → ℂ) := by
    refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      ((Lp.memLp u).locallyIntegrable (by norm_num)) fun g hg hgc => ?_
    have hgc' : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
    have hg' : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : 𝓢(ℂ, ℂ), ψ = hgc'.toSchwartzMap hg' := ⟨_, rfl⟩
    have hψ : ∀ x, ψ x = (g x : ℂ) := fun x => by rw [hψdef]; rfl
    have hψc : ∀ x, conj (ψ x) = ψ x := fun x => by rw [hψ]; exact Complex.conj_ofReal _
    have hL : ∫ x, g x • 𝓕 K x = ∫ x, K x * 𝓕 (ψ : ℂ → ℂ) x := by
      rw [← integral_fourier_mul_schwartz hK ψ]
      congr 1; funext x; rw [hψ, Complex.real_smul, mul_comm]
    have h1 : ∫ x, g x • (u : ℂ → ℂ) x = ⟪ψ.toLp 2, u⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
      rw [hx, hψ, Complex.real_smul]
      simp only [RCLike.inner_apply, Complex.conj_ofReal]
      ring
    have h2 : ⟪ψ.toLp 2, u⟫_ℂ = ⟪(𝓕⁻ ψ).toLp 2, hK2.toLp K⟫_ℂ := by
      rw [hu, inner_fourier_aux, SchwartzMap.toLp_fourierInv_eq]
    have h3 : ⟪(𝓕⁻ ψ).toLp 2, hK2.toLp K⟫_ℂ = ∫ x, conj (𝓕⁻ (ψ : ℂ → ℂ) x) * K x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(𝓕⁻ ψ).coeFn_toLp 2 volume, hK2.coeFn_toLp] with x hx hx'
      rw [hx, hx', SchwartzMap.fourierInv_coe]
      simp only [RCLike.inner_apply]
      ring
    rw [hL, h1, h2, h3]
    congr 1; funext x
    rw [conj_fourierInv_of_real _ hψc, mul_comm]
  exact (Lp.memLp u).ae_eq hae.symm
