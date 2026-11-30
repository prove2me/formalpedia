-- Prove2me | solution 1 for Auto.nrm2_bigU_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:14:12.921436+00:00
-- url     : https://prove2.me/submissions/5cfe363d-112d-4c9d-b781-ab0970cbfebb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_76.hex_f5.Thm_Auto_continuous_Kker
public import Theorems.hex_4f.hex_8e.Thm_Auto_bigU_eq_integral
public import Theorems.hex_94.hex_b2.Thm_Auto_integrable_conj_bigU_mul
public import Theorems.hex_68.hex_e0.Thm_Auto_integrable_normSq_bigU
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg
public import Theorems.hex_21.hex_ac.Thm_Auto_KkerL1_le
public import Theorems.hex_e8.hex_84.Thm_Auto_aestronglyMeasurable_bigU
public import Theorems.hex_23.hex_9c.Thm_Auto_aestronglyMeasurable_bigV
public import Theorems.hex_a7.hex_b6.Thm_Auto_continuous_weight_kernel_pairing
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_74.hex_6f.Thm_Auto_integrable_mul_of_sq
public import Theorems.hex_ad.hex_ff.Thm_Auto_integrable_sq_bigV
public import Theorems.hex_fe.hex_46.Thm_Auto_integral_mul_le_nrm2
public import Theorems.hex_a4.hex_d4.Thm_Auto_integral_sq_bigVphase_le_of_extra
public import Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq
public import Theorems.hex_7d.hex_98.Thm_Auto_nrmS_pow_four
public import Theorems.hex_16.hex_5a.Thm_Auto_orderedSuperorthogonal_phaseFamily
public import Theorems.hex_ff.hex_ab.Thm_Auto_swap_weight_bigVphase
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (s : ℕ) :
    nrm2 μ (fun x ↦ ‖bigU f s x‖) ≤ 2 * psiL1 * nrmS μ f ^ 2 := by
  set P : ℝ := nrm2 μ (fun x ↦ ‖bigU f s x‖) with hP
  have hPnn : 0 ≤ P := nrm2_nonneg _ _
  have hBnn : (0:ℝ) ≤ 2 * nrmS μ f ^ 2 := by positivity
  have hmeasU := aestronglyMeasurable_bigU hf.memLp s
  have hsqU : MeasureTheory.Integrable (fun x ↦ ‖bigU f s x‖ ^ 2) μ :=
    integrable_normSq_bigU hf.memLp s
  -- the uniform `L²` bound on `V(θ)`, with no logarithmic loss
  have hV : ∀ θ : ℝ, nrm2 μ (fun x ↦ |bigVphase f θ x|) ≤ 2 * nrmS μ f ^ 2 := by
    intro θ
    refine nrm2_le_of_sq_le hBnn ?_
    have h := integral_sq_bigVphase_le_of_extra hf h29 θ
    have heq : (∫ x, |bigVphase f θ x| ^ 2 ∂μ) = ∫ x, bigVphase f θ x ^ 2 ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sq_abs _)
    rw [heq]
    calc (∫ x, bigVphase f θ x ^ 2 ∂μ) ≤ 4 * pow4S μ f := h
      _ = (2 * nrmS μ f ^ 2) ^ 2 := by rw [← nrmS_pow_four]; ring
  -- Cauchy-Schwarz in `x`
  have hJ : ∀ θ : ℝ,
      ‖∫ x, conj (bigU f s x) * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ‖
        ≤ P * (2 * nrmS μ f ^ 2) := by
    intro θ
    have hmemθ := (orderedSuperorthogonal_phaseFamily hf θ).memLp
    have hsqV : MeasureTheory.Integrable (fun x ↦ |bigVphase f θ x| ^ 2) μ := by
      refine (integrable_sq_bigV hmemθ).congr (MeasureTheory.ae_of_all _ fun x ↦ ?_)
      simp only [bigVphase]
      rw [sq_abs]
    have hmeasV : MeasureTheory.AEStronglyMeasurable
        (fun x ↦ |bigVphase f θ x|) μ := by
      refine ((aestronglyMeasurable_bigV hmemθ).norm).congr
        (MeasureTheory.ae_of_all _ fun x ↦ ?_)
      simp only [bigVphase, Real.norm_eq_abs]
    have hprod : MeasureTheory.Integrable
        (fun x ↦ ‖bigU f s x‖ * |bigVphase f θ x|) μ :=
      integrable_mul_of_sq hsqU hsqV (hmeasU.norm.mul hmeasV)
    have h1 : ‖∫ x, conj (bigU f s x) * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ‖
        ≤ ∫ x, ‖bigU f s x‖ * |bigVphase f θ x| ∂μ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
      simp only []
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    refine h1.trans ((integral_mul_le_nrm2 hsqU hsqV hprod).trans ?_)
    exact mul_le_mul_of_nonneg_left (hV θ) hPnn
  -- pair `U_s` against itself through the kernel
  have hAnn : (0:ℝ) ≤ ∫ x, ‖bigU f s x‖ ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ by positivity
  have hAc : (∫ x, conj (bigU f s x) * bigU f s x ∂μ)
      = (((∫ x, ‖bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ) := by
    have hx : ∀ x : α, conj (bigU f s x) * bigU f s x
        = ((‖bigU f s x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [mul_comm, Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq]
    rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hx)]
    exact integral_complex_ofReal
  have hswap : (∫ x, conj (bigU f s x) * bigU f s x ∂μ)
      = ∫ θ in (0:ℝ)..1, Kker s θ *
          ∫ x, conj (bigU f s x) * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ := by
    have hx : ∀ x : α, conj (bigU f s x) * bigU f s x
        = conj (bigU f s x) * (∫ θ in (0:ℝ)..1, Kker s θ *
            (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))) := by
      intro x
      rw [← bigU_eq_integral]
    rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hx)]
    exact swap_weight_bigVphase (fun x ↦ conj (bigU f s x)) (Kker s) (continuous_Kker s)
      (integrable_conj_bigU_mul hf.memLp s)
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Kker s θ *
      ∫ x, conj (bigU f s x) * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ)
      MeasureTheory.volume 0 1 :=
    (continuous_weight_kernel_pairing (fun x ↦ conj (bigU f s x)) (Kker s)
      (continuous_Kker s) (integrable_conj_bigU_mul hf.memLp s)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ ‖Kker s θ‖ * (P * (2 * nrmS μ f ^ 2)))
      MeasureTheory.volume 0 1 :=
    (((continuous_Kker s).norm).mul continuous_const).intervalIntegrable _ _
  have hchain : (∫ x, ‖bigU f s x‖ ^ 2 ∂μ)
      ≤ KkerL1 s * (P * (2 * nrmS μ f ^ 2)) := by
    have hnorm : ‖(((∫ x, ‖bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ)‖ = ∫ x, ‖bigU f s x‖ ^ 2 ∂μ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hAnn]
    calc (∫ x, ‖bigU f s x‖ ^ 2 ∂μ)
        = ‖(((∫ x, ‖bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ)‖ := hnorm.symm
      _ = ‖∫ θ in (0:ℝ)..1, Kker s θ *
            ∫ x, conj (bigU f s x) *
              (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ‖ := by rw [← hAc, hswap]
      _ ≤ ∫ θ in (0:ℝ)..1, ‖Kker s θ *
            ∫ x, conj (bigU f s x) *
              (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ θ in (0:ℝ)..1, ‖Kker s θ‖ * (P * (2 * nrmS μ f ^ 2)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hi1.norm hi2 ?_
          intro θ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hJ θ) (norm_nonneg _)
      _ = KkerL1 s * (P * (2 * nrmS μ f ^ 2)) := by
          rw [intervalIntegral.integral_mul_const, ← KkerL1]
  rw [← nrm2_sq μ (fun x ↦ ‖bigU f s x‖), ← hP] at hchain
  have hfinal : P ^ 2 ≤ psiL1 * (P * (2 * nrmS μ f ^ 2)) :=
    hchain.trans (mul_le_mul_of_nonneg_right (KkerL1_le s) (by positivity))
  rcases eq_or_lt_of_le hPnn with hp | hp
  · rw [← hp]
    nlinarith [psiL1_nonneg, sq_nonneg (nrmS μ f)]
  · nlinarith [hfinal, hp]
end Auto
