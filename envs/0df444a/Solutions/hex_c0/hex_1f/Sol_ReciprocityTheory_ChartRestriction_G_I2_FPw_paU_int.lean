-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.paU_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:14.27434+00:00
-- url     : https://prove2.me/submissions/9f15a264-70b6-4a7b-9919-92b5baf1c3c4

import Definitions.hex_f5.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_HfEqInner
import Definitions.hex_a5.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaUContinuous
import Theorems.hex_81.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_continuous
import Theorems.hex_67.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_norm_mul
import Theorems.hex_a3.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paK_integrable
import Theorems.hex_72.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_continuous
import Theorems.hex_20.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_growth
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_continuous
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {F G : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c)
    (hG : G ∈ paPoly c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : EuclideanSpace ℂ ι,
      Integrable (fun v => ‖paU q a F v‖ * ‖G v‖ * paW q v) ∧
      ∫ v, ‖paU q a F v‖ * ‖G v‖ * paW q v ≤
        C * ((1 + ‖a‖) ^ (2 * c) * Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4)) := by
  obtain ⟨C1, hC1, hF1⟩ := paPoly_growth hF
  obtain ⟨C2, hC2, hG1⟩ := paPoly_growth hG
  have hK := paK_integrable (ι := ι) hq c
  have hK0 : 0 ≤ ∫ u, paK (ι := ι) q c u :=
    integral_nonneg fun u => by unfold paK; positivity
  refine ⟨C1 * C2 * ∫ u, paK q c u, by positivity, fun a => ?_⟩
  set A : ℝ := (1 + ‖a‖) ^ (2 * c) * Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4) with hA
  have hbound : ∀ v, ‖paU q a F v‖ * ‖G v‖ * paW q v ≤
      C1 * C2 * A * paK q c (v - (1 / 2 : ℂ) • a) := by
    intro v
    have e := paU_norm_mul q a v F
    rw [mul_right_comm, e]
    set u := v - (1 / 2 : ℂ) • a with hu
    have hva : v - a = u - (1 / 2 : ℂ) • a := by
      rw [hu, sub_sub, ← add_smul]
      norm_num
    have hv : v = u + (1 / 2 : ℂ) • a := by rw [hu, sub_add_cancel]
    have hhalf : ‖(1 / 2 : ℂ) • a‖ = ‖a‖ / 2 := by
      rw [norm_smul]
      norm_num
      ring
    have hu0 := norm_nonneg u
    have ha0 := norm_nonneg a
    have h1 : 1 + ‖v - a‖ ≤ (1 + ‖u‖) * (1 + ‖a‖) := by
      have := norm_sub_le u ((1 / 2 : ℂ) • a)
      rw [hva]
      nlinarith
    have h2 : 1 + ‖v‖ ≤ (1 + ‖u‖) * (1 + ‖a‖) := by
      have := norm_add_le u ((1 / 2 : ℂ) • a)
      rw [hv]
      nlinarith
    have hE1 := Real.exp_pos (-(q * Real.pi) * ‖u‖ ^ 2)
    have hE2 := Real.exp_pos (-(q * Real.pi) * ‖a‖ ^ 2 / 4)
    calc ‖F (v - a)‖ * (Real.exp (-(q * Real.pi) * ‖u‖ ^ 2) *
          Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4)) * ‖G v‖
        ≤ (C1 * (1 + ‖v - a‖) ^ c) * (Real.exp (-(q * Real.pi) * ‖u‖ ^ 2) *
          Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4)) * (C2 * (1 + ‖v‖) ^ c) := by
          gcongr
          · exact hF1 _
          · exact hG1 _
      _ = C1 * C2 * ((1 + ‖v - a‖) ^ c * (1 + ‖v‖) ^ c) *
          (Real.exp (-(q * Real.pi) * ‖u‖ ^ 2) * Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4)) := by ring
      _ ≤ C1 * C2 * (((1 + ‖u‖) * (1 + ‖a‖)) ^ c * ((1 + ‖u‖) * (1 + ‖a‖)) ^ c) *
          (Real.exp (-(q * Real.pi) * ‖u‖ ^ 2) * Real.exp (-(q * Real.pi) * ‖a‖ ^ 2 / 4)) := by
          gcongr
      _ = C1 * C2 * A * paK q c u := by
          rw [hA]
          unfold paK
          rw [← pow_add, ← two_mul, mul_pow]
          ring
  have hcont : Continuous fun v => ‖paU q a F v‖ * ‖G v‖ * paW q v :=
    ((paU_continuous a hF).norm.mul (paPoly_continuous hG).norm).mul (paW_continuous q)
  have hKa : Integrable fun v => C1 * C2 * A * paK q c (v - (1 / 2 : ℂ) • a) :=
    (hK.comp_sub_right _).const_mul _
  have hint : Integrable fun v => ‖paU q a F v‖ * ‖G v‖ * paW q v :=
    hKa.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (paW_pos q v).le)]
      exact hbound v)
  refine ⟨hint, ?_⟩
  calc ∫ v, ‖paU q a F v‖ * ‖G v‖ * paW q v
      ≤ ∫ v, C1 * C2 * A * paK q c (v - (1 / 2 : ℂ) • a) := integral_mono hint hKa hbound
    _ = C1 * C2 * A * ∫ u, paK q c u := by
        rw [integral_const_mul, integral_sub_right_eq_self]
    _ = C1 * C2 * (∫ u, paK q c u) * A := by ring
end ReciprocityTheory.ChartRestriction.G.I2.FPw
