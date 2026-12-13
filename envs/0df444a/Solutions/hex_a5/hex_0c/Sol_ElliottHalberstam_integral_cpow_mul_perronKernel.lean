-- Prove2me | solution 1 for ElliottHalberstam.integral_cpow_mul_perronKernel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:48.329687+00:00
-- url     : https://prove2.me/submissions/f1eefbc5-f79a-4468-a7f6-6ff7266b1e1c

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel
import Theorems.hex_20.hex_72.Thm_ElliottHalberstam_fourier_perronFun
import Theorems.hex_92.hex_2a.Thm_ElliottHalberstam_norm_perronKernel_le

section
open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

theorem perronFun_eq_indicator (c : ℝ) :
    perronFun c = Set.indicator (Ici (0 : ℝ))
      (fun v : ℝ ↦ cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v)) := by
  funext v
  simp [perronFun, Set.indicator]

theorem continuous_perronFun (c : ℝ) : Continuous (perronFun c) := by
  unfold perronFun
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro v hv
  simp [← hv]

theorem integrable_perronFun {c : ℝ} (hc : 0 < c) : Integrable (perronFun c) := by
  rw [perronFun_eq_indicator, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa using hc) 0).sub
    (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)

theorem measurable_perronKernel (c : ℝ) : Measurable (perronKernel c) := by
  unfold perronKernel
  fun_prop

theorem integrable_perronKernel {c : ℝ} (hc : 1 ≤ c) : Integrable (perronKernel c) :=
  Integrable.mono' ((integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul 4)
    (measurable_perronKernel c).aestronglyMeasurable
    (Eventually.of_forall (norm_perronKernel_le hc))

/-- Fourier inversion for `perronFun`. -/
theorem integral_exp_mul_perronKernel {c : ℝ} (hc : 1 ≤ c) (u : ℝ) :
    ∫ ξ : ℝ, cexp (↑(2 * π * (ξ * u)) * I) * perronKernel c ξ = perronFun c u := by
  have hc0 : 0 < c := by linarith
  have hF : 𝓕 (perronFun c) = perronKernel c := funext (fourier_perronFun hc0)
  have h := (integrable_perronFun hc0).fourierInv_fourier_eq
    (by rw [hF]; exact integrable_perronKernel hc) (continuous_perronFun c).continuousAt (v := u)
  rw [hF, Real.fourierInv_eq'] at h
  simpa [mul_comm] using h

end ElliottHalberstam
end

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam
theorem solution {c : ℝ} (hc : 1 ≤ c) {w : ℝ} (hw : 0 < w) :
    ∫ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = if 1 ≤ w then ((1 - 1 / w : ℝ) : ℂ) else 0 := by
  have h := integral_exp_mul_perronKernel hc (Real.log w)
  have hcpow : ∀ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I)
      = ((w ^ c : ℝ) : ℂ) * cexp (↑(2 * π * (ξ * Real.log w)) * I) := by
    intro ξ
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le,
      Real.rpow_def_of_pos hw, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcpow' : ∀ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = ((w ^ c : ℝ) : ℂ) * (cexp (↑(2 * π * (ξ * Real.log w)) * I) * perronKernel c ξ) :=
    fun ξ ↦ by rw [hcpow, mul_assoc]
  simp_rw [hcpow']
  rw [integral_const_mul, h, perronFun]
  have hiff : 0 ≤ Real.log w ↔ 1 ≤ w := Real.log_nonneg_iff hw
  by_cases h1 : 1 ≤ w
  · rw [if_pos (hiff.2 h1), if_pos h1]
    have e1 : cexp (-(c : ℂ) * (Real.log w : ℝ)) = ((w ^ (-c) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hw, Complex.ofReal_exp]; congr 1; push_cast; ring
    have e2 : cexp (-((c : ℂ) + 1) * (Real.log w : ℝ)) = ((w ^ (-(c + 1)) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hw, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [e1, e2, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_neg hw.le, Real.rpow_neg hw.le, Real.rpow_add hw, Real.rpow_one]
    have : w ^ c ≠ 0 := (Real.rpow_pos_of_pos hw c).ne'
    field_simp
  · rw [if_neg (fun h' ↦ h1 (hiff.1 h')), if_neg h1, mul_zero]
