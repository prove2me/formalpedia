-- Prove2me | solution 1 for Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:26:12.065789+00:00
-- url     : https://prove2.me/submissions/d9a4ba94-db42-4562-b46b-08b6c4b3d8ed

import Theorems.hex_60.hex_fb.Thm_Loeffen2008_Full_general_positive_exit_ratio
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_eb.hex_6b.Thm_AvramDividend_Classical_levy_positive_root_unrestricted_upcrossing_discount_bound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    (∀ x > 0, 0 < deriv W x) ∧ Tendsto (deriv W) atTop atTop ∧
      ∃ φ : ℝ, 0 < φ ∧ ∀ x > 0, φ * W x ≤ deriv W x := by
  let φ := Noba2018.Periodic.phi X q
  have hRisk : Noba2018.Periodic.RiskModel X := ⟨hX,inferInstance,hcomplete⟩
  obtain ⟨hφ,hroot,_⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
    X hRisk q hq
  have hwpos (x : ℝ) (hx : 0 < x) : 0 < W x :=
    (Loeffen2008.Full.general_positive_exit_ratio X hX hcomplete q hq W hW hreg
      x x hx hx.le le_rfl).1
  let U : ℝ → ℝ := fun x => Real.exp (-φ*x) * W x
  have hm : MonotoneOn U (Ioi 0) := by
    intro a ha b hb hab
    obtain ⟨hWb,he⟩ := Loeffen2008.Full.general_positive_exit_ratio X hX hcomplete
      q hq W hW hreg b a hb ha.le hab
    have hu := levy_positive_root_unrestricted_upcrossing_discount_bound
      X q hq φ hφ hroot.1.2 (b-a) (sub_nonneg.mpr hab)
    have hExit :
        twoSidedExitExpectation X q b a ≤
          ∫⁻ ω, if twoSidedExitUpTimeCorrected X (b-a) ω < ⊤ then
            ENNReal.ofReal (Real.exp (-(q * ENNReal.toReal
              (twoSidedExitUpTimeCorrected X (b-a) ω)))) else 0 ∂P := by
      unfold twoSidedExitExpectation
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : twoSidedExitUpTime X (b-a) ω < twoSidedExitDownTime X (-a) ω
      · have ht : twoSidedExitUpTimeCorrected X (b-a) ω < ⊤ := h.trans_le le_top
        have hSame : twoSidedExitUpTime X (b-a) ω = twoSidedExitUpTimeCorrected X (b-a) ω := rfl
        rw [if_pos h, if_pos ht, hSame]
      · simp only [if_neg h, zero_le]
    have hle : W a ≤ Real.exp (-(φ*(b-a))) * W b :=
      (div_le_iff₀ hWb).mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
        (he ▸ hExit.trans hu))
    change Real.exp (-φ*a)*W a ≤ Real.exp (-φ*b)*W b
    calc
      _ ≤ Real.exp (-φ*a)*(Real.exp (-(φ*(b-a)))*W b) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hGrad (x : ℝ) (hx : 0 < x) : φ * W x ≤ deriv W x := by
    have hw := (hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
    have hlin : HasDerivAt (fun z : ℝ => -φ*z) (-φ) x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (-φ)
    have hExp : HasDerivAt (fun z : ℝ => Real.exp (-φ*z))
        (Real.exp (-φ*x)*(-φ)) x := by
      exact (Real.hasDerivAt_exp (-φ*x)).comp x hlin
    have hU : HasDerivAt U (Real.exp (-φ*x)*(-φ)*W x + Real.exp (-φ*x)*deriv W x) x := by
      exact hExp.mul hw.hasDerivAt
    have hn : 0 ≤ derivWithin U (Ioi 0) x := hm.derivWithin_nonneg
    rw [derivWithin_of_isOpen isOpen_Ioi hx, hU.deriv] at hn
    have hh : 0 ≤ Real.exp (-φ*x)*(deriv W x-φ*W x) := by
      linear_combination hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (Real.exp_pos _))
  refine ⟨fun x hx => (mul_pos hφ (hwpos x hx)).trans_le (hGrad x hx), ?_, ⟨φ,hφ,hGrad⟩⟩
  let C := (φ * Real.exp (-φ)) * W 1
  have hC : 0 < C := mul_pos (mul_pos hφ (Real.exp_pos _)) (hwpos 1 zero_lt_one)
  have he : Tendsto (fun x : ℝ => C*Real.exp (φ*x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hφ)).const_mul_atTop hC
  refine tendsto_atTop_mono' atTop ?_ he
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hu := hm (mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1))
    (mem_Ioi.mpr (zero_lt_one.trans_le hx)) hx
  have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg hφ.le (Real.exp_nonneg (φ*x)))
  have heq : Real.exp (φ*x) * Real.exp (-φ*x) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have A : C*Real.exp (φ*x) ≤ φ*W x := by
    change (φ*Real.exp (φ*x))*(Real.exp (-φ*1)*W 1) ≤
      (φ*Real.exp (φ*x))*(Real.exp (-φ*x)*W x) at hh
    calc
      _ = (φ*Real.exp (φ*x))*(Real.exp (-φ*1)*W 1) := by
        simp [C]; ring
      _ ≤ _ := hh
      _ = _ := by
        linear_combination φ*W x*heq
  exact A.trans (hGrad x (zero_lt_one.trans_le hx))
