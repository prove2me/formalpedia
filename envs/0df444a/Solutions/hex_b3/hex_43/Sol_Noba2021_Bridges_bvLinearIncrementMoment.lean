-- Prove2me | solution 1 for Noba2021.Bridges.bvLinearIncrementMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:19:41.955003+00:00
-- url     : https://prove2.me/submissions/9b81fc1b-b2db-48c4-9530-3f4507cddeaf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_32.hex_77.Thm_Noba2021_Bridges_scaledBVLawMoment
import Theorems.hex_a1.hex_c3.Thm_Noba2021_Bridges_fullMomentImaginaryBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hσ : M.σ2 = 0) (hν : Integrable (fun z : ℝ => |z|) M.ν) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal |M.X t ω| ∂P) ≤ (t : ℝ≥0∞) * C := by
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite _ ⟨M.triplet.1,M.triplet.2.1⟩
  have hhν : (∫⁻ z, ENNReal.ofReal |z| ∂M.ν) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mp hν.2
  obtain ⟨ψ,hchar,hRe,hIm⟩ := Noba2021.Bridges.temporalCharacteristicComponents M
  obtain ⟨B,hB,hBi⟩ := Noba2021.Bridges.fullMomentImaginaryBound M.ν hν M.γ
  obtain ⟨K,hK,hKB⟩ := Noba2021.Bridges.scaledBVLawMoment M.ν hhν B hB
  refine ⟨K,hK,?_⟩
  intro t
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht
  · have he : t = 0 := NNReal.eq (by simpa using ht0.symm)
    simp [he,M.levy.start_zero]
  · let r : ℝ := t
    let Y (ω : Ω) : ℝ := M.X t ω/r
    have hXt : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
    have hY : Measurable Y := hXt.div_const _
    let μ := P.map Y
    letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hY.aemeasurable
    let Ψ (ξ : ℝ) : ℂ := (↑r : ℂ)*ψ (ξ/r)
    have hch (ξ : ℝ) : charFun μ ξ = Complex.exp (Ψ ξ) := by
      rw [← hchar t (ξ/r)]
      let f (z : ℝ) : ℂ := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
      let g (z : ℝ) : ℂ := Complex.exp (↑(ξ/r)*(z:ℂ)*Complex.I)
      have hf : Continuous f := by unfold f; fun_prop
      have hg : Continuous g := by unfold g; fun_prop
      rw [charFun_apply_real,charFun_apply_real]
      change (∫ z, f z ∂μ) = ∫ z, g z ∂(P.map (M.X t))
      rw [integral_map hY.aemeasurable hf.measurable.aestronglyMeasurable,
        integral_map hXt.aemeasurable hg.measurable.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [f,g,Y]
      congr 1
      push_cast
      ring
    have hre (ξ : ℝ) : Integrable (fun z : ℝ => 1-Real.cos (ξ*(z/r))) M.ν ∧
        -(Ψ ξ).re = r * ∫ z, (1-Real.cos (ξ*(z/r))) ∂M.ν := by
      have H (z : ℝ) : ξ*(z/r) = (ξ/r)*z := by ring
      simp_rw [H]
      refine ⟨(hRe (ξ/r)).1,?_⟩
      simp only [Ψ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        neg_mul_eq_mul_neg, (hRe (ξ/r)).2,hσ,NNReal.coe_zero,zero_mul,zero_div,zero_add]
    have him (ξ : ℝ) : |(Ψ ξ).im| ≤ B*|ξ| := by
      have h := hBi (ξ/r)
      rw [← hIm] at h
      simp only [Ψ,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
        abs_of_pos (show 0 < r from ht)]
      calc
        _ ≤ r*(B*|ξ/r|) := mul_le_mul_of_nonneg_left h ht.le
        _ = _ := by rw [abs_div,abs_of_pos (show 0 < r from ht)]; field_simp [show r ≠ 0 from ht.ne']
    have h := hKB r μ Ψ ht hch hre him
    have hme : Measurable (fun z : ℝ => ENNReal.ofReal |z|) := measurable_abs.ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal |z| ∂(P.map Y)) ≤ K at h
    rw [lintegral_map hme hY] at h
    have he (ω : Ω) : ENNReal.ofReal |M.X t ω| =
        (t : ℝ≥0∞) * ENNReal.ofReal |Y ω| := by
      rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul t.coe_nonneg]
      congr 1
      change |M.X t ω| = (t:ℝ) * |M.X t ω / (t:ℝ)|
      rw [abs_div,abs_of_pos ht]
      exact (mul_div_cancel₀ _ ht.ne').symm
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    gcongr
