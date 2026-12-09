-- Prove2me | solution 1 for Noba2021.Bridges.largeJumpMomentImpliesUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:01:35.178424+00:00
-- url     : https://prove2.me/submissions/62bf0bc7-86c7-4e14-bb46-9618aab9a4ad

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
import Theorems.hex_58.hex_af.Thm_Noba2021_Bridges_cosineTonelliLevyMomentSufficient
import Theorems.hex_7a.hex_0c.Thm_Noba2021_Bridges_cosineTonelliFiniteMeasureMoment
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_3c.hex_59.Thm_Noba2021_Bridges_realPartLevyExponent
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hbig : (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) :
    Integrable (M.X 1) P := by
  let μ := P.map (M.X 1)
  have hm : Measurable (M.X 1) := (M.adapted 1).mono (F.le 1) le_rfl
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hn : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have hbig' : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hbig⟩
  obtain ⟨D,hD,hDb⟩ := Noba2021.Bridges.compensatedSineIntegralBound M.ν hn hbig'
  obtain ⟨Ψ,hψ,hre,hb,him⟩ := Noba2021.Bridges.realPartLevyExponent M
  let C := (M.σ2 : ℝ)/2 + 2 * ∫ z, min (1:ℝ) (z^2) ∂M.ν
  let K := ((M.σ2:ℝ) + (|M.γ|+D)^2)/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hIm (t : ℝ) (ht : |t| ≤ 1) : |(Ψ t).im| ≤ (|M.γ|+D)*|t| := by
    rw [him]
    calc
      _ ≤ |M.γ*t| + |∫ z, Real.sin (t*z) - (if |z| < 1 then t*z else 0) ∂M.ν| :=
        abs_add_le _ _
      _ ≤ |M.γ| * |t| + D*|t| := by rw [abs_mul]; exact add_le_add le_rfl (hDb t ht)
      _ = _ := by ring
  have hle (t : ℝ) (ht : t ∈ Ioc 0 1) :
      (∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) ≤
        ENNReal.ofReal K +
          ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂M.ν := by
    have hab : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hb' := hb t hab
    have hC : -C ≤ (Ψ t).re := by simpa [C] using neg_le_neg hb'.2
    have h0 : (Ψ t).re ≤ 0 := neg_nonneg.mp hb'.1
    have hreal := (Noba2021.Bridges.characteristicRealExponentBounds (Ψ t) C h0 hC).2.2
    have hcosint : Integrable (fun z : ℝ => (1-Real.cos (t*z))/t^2) M.ν :=
      (hre t).1.div_const _
    rw [Noba2021.Bridges.cosineCharacteristicKernel μ t,
      ← ofReal_integral_eq_lintegral_ofReal hcosint
        (Eventually.of_forall (fun z => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))),
      integral_div, ← ENNReal.ofReal_add hK (div_nonneg
        (integral_nonneg (fun z => sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _))]
    have hψ' : charFun μ t = Complex.exp (Ψ t) := hψ t
    rw [hψ']
    apply ENNReal.ofReal_le_ofReal
    have ht2 : 0 < t^2 := sq_pos_of_pos ht.1
    have hImSq : (Ψ t).im^2 ≤ ((|M.γ|+D)*t)^2 := by
      have hh := hIm t hab
      rw [abs_of_pos ht.1] at hh
      rw [← sq_abs ((Ψ t).im)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [div_le_iff₀ ht2]
    have hkel : (K+(∫ z, (1-Real.cos (t*z)) ∂M.ν)/t^2)*t^2 =
        K*t^2 + ∫ z, (1-Real.cos (t*z)) ∂M.ν := by
      rw [add_mul,div_mul_cancel₀ _ ht2.ne']
    rw [hkel]
    dsimp [K]
    nlinarith [(hre t).2]
  have hmoment : Integrable (fun z : ℝ => |z|) μ := by
    apply (Noba2021.Bridges.cosineTonelliFiniteMeasureMoment μ).mpr
    apply (setLIntegral_mono' measurableSet_Ioc hle).trans_lt
    rw [lintegral_add_left measurable_const]
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_,Noba2021.Bridges.cosineTonelliLevyMomentSufficient M.ν hn hbig⟩
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hAbs := (integrable_map_measure measurable_abs.aestronglyMeasurable hm.aemeasurable).mp hmoment
  change Integrable (fun ω => |M.X 1 ω|) P at hAbs
  simp_rw [← Real.norm_eq_abs] at hAbs
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp hAbs
