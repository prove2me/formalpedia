-- Prove2me | solution 1 for Noba2021.Bridges.levySmallTimeTailAndAbsolute
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:31:46.109962+00:00
-- url     : https://prove2.me/submissions/74e2d355-8001-4022-ae3e-cbc58eb93fdf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_19.hex_c8.Thm_Noba2021_Bridges_levySmallTimeMixedMoment
import Theorems.hex_76.hex_da.Thm_Noba2021_Bridges_absoluteMomentFromMixedTruncation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ r > (0:ℝ), ∀ t : ℝ≥0, t≤1 →
        P {ω | r≤|M.X t ω|} ≤ (t:ℝ≥0∞)*(C/ENNReal.ofReal (min (r^2) r))) ∧
      (∀ t : ℝ≥0, 0<t → t≤1 → ∀ u≤t,
        (∫⁻ ω, ENNReal.ofReal |M.X u ω| ∂P) ≤
          ENNReal.ofReal (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ))) := by
  obtain ⟨C,hC,h⟩ := Noba2021.Bridges.levySmallTimeMixedMoment M hM
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  refine ⟨C,hC,?_,?_⟩
  · intro r hr t ht
    let A := {ω | r≤|M.X t ω|}
    let c := ENNReal.ofReal (min (r^2) r)
    have hc : c≠0 := (ENNReal.ofReal_pos.mpr (lt_min (by positivity) hr)).ne'
    have hc' : c≠⊤ := ENNReal.ofReal_ne_top
    have hA : MeasurableSet A := measurableSet_le measurable_const (hm t).abs
    have hP : (∫⁻ ω in A, c ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (min ((M.X t ω)^2) |M.X t ω|) ∂P := by
      rw [← lintegral_indicator hA]
      apply lintegral_mono
      intro ω
      by_cases hw : ω∈A
      · rw [indicator_of_mem hw]
        apply ENNReal.ofReal_le_ofReal
        refine min_le_min ?_ hw
        have hω : r ≤ |M.X t ω| := hw
        nlinarith [sq_abs (M.X t ω),sq_nonneg (|M.X t ω|-r)]
      · simp [indicator_of_notMem hw]
    rw [lintegral_const, Measure.restrict_apply_univ,mul_comm] at hP
    have H := hP.trans (h t ht)
    have H' := (ENNReal.le_div_iff_mul_le (.inl hc) (.inl hc')).mpr H
    simpa only [A,c,div_eq_mul_inv,mul_assoc] using H'
  · intro t ht ht₁ u hu
    let ν := P.map (M.X u)
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hm u).aemeasurable
    let m := (t:ℝ)*C.toReal
    have mpos : 0 ≤ m := by unfold m; positivity
    have hm' : ENNReal.ofReal m=(t:ℝ≥0∞)*C := by
      unfold m
      rw [ENNReal.ofReal_mul t.coe_nonneg,ENNReal.ofReal_toReal hC.ne,ENNReal.ofReal_coe_nnreal]
    have hB : (∫⁻ z, ENNReal.ofReal (min (z^2) |z|) ∂ν)≤ENNReal.ofReal m := by
      rw [show ν=P.map (M.X u) from rfl,lintegral_map (by fun_prop) (hm u),hm']
      refine (h u (hu.trans ht₁)).trans ?_; gcongr
    obtain ⟨hI,hE⟩ := Noba2021.Bridges.absoluteMomentFromMixedTruncation ν m (Real.sqrt (t:ℝ))
      mpos (Real.sqrt_pos.mpr (by exact_mod_cast ht)) hB
    rw [← lintegral_map (Measurable.ennreal_ofReal measurable_abs) (hm u),
      ← ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall abs_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    unfold m at hE
    linarith
