-- Prove2me | solution 1 for Kyprianou.Ch09.sourceZeroDiscountWhFromSurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:52:02.224537+00:00
-- url     : https://prove2.me/submissions/21843601-d88e-48dc-99e7-3b5cd9430843

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Theorems.hex_8f.hex_95.Thm_Kyprianou_Ch08_StageB_source_result81_one_sided_passage
import Theorems.hex_8e.hex_f0.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_ii_v2
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Mathlib.Tactic.Ring


open MeasureTheory Set Filter
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal ENNReal Topology

/-- A nonnegative real random variable's Laplace moment at one, written as
the weighted integral of its cumulative distribution function. -/
private theorem cdfLaplaceAtOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hN : ∀ᵐ w ∂P, 0 ≤ Y w) :
    (∫ w, Real.exp (-Y w) ∂P) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (P {w | Y w ≤ x}).toReal := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let J : Ω × ℝ → ℝ := fun p => if Y p.1 ≤ p.2 then Real.exp (-p.2) else 0
  have hm : Measurable J := by
    apply Measurable.ite (measurableSet_le (hY.comp measurable_fst) measurable_snd)
    · exact Real.continuous_exp.measurable.comp measurable_snd.neg
    · exact measurable_const
  have hi : Integrable J (P.prod μ) := by
    have hIm := (integrableOn_exp_neg_Ioi 0).comp_snd P
    apply hIm.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      dsimp only [J]
      split <;> simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),Real.exp_nonneg]
  have hl : ∀ᵐ w ∂P, (∫ x, J (w,x) ∂μ) = Real.exp (-Y w) := by
    filter_upwards [hN] with w hw
    have he : (fun x => J (w,x)) =ᵐ[μ] (Ioi (Y w)).indicator (fun x => Real.exp (-x)) := by
      have hExcept : ∀ᵐ x ∂μ, x ≠ Y w := by
        apply ae_iff.mpr
        have heq : {x : ℝ | ¬ x ≠ Y w} = {Y w} := by ext x; simp
        rw [heq]
        dsimp [μ]
        rw [Measure.restrict_apply (measurableSet_singleton (Y w))]
        exact measure_mono_null inter_subset_left (measure_singleton (Y w))
      filter_upwards [hExcept] with x hx
      have hxx : Y w ≤ x ↔ Y w < x := ⟨fun h => lt_of_le_of_ne h (Ne.symm hx),le_of_lt⟩
      by_cases hh : Y w < x <;> simp [J,hxx,hh,Set.indicator,mem_Ioi]
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioi]
    change (∫ x, Real.exp (-x) ∂((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi (Y w)))) = _
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hw),
      integral_exp_neg_Ioi]
  have hr (x : ℝ) : (∫ w, J (w,x) ∂P) =
      Real.exp (-x) * (P {w | Y w ≤ x}).toReal := by
    change (∫ w, {v | Y v ≤ x}.indicator (fun _ => Real.exp (-x)) w ∂P) = _
    rw [integral_indicator_const (Real.exp (-x)) (measurableSet_le hY measurable_const)]
    simp [smul_eq_mul,measureReal_def,mul_comm]
  rw [←integral_congr_ae hl, ←integral_prod J hi, integral_prod_symm J hi]
  exact integral_congr_ae (Eventually.of_forall hr)


set_option autoImplicit false

/-- The perpetual source infimum transform equals the zero-discount
Esscher coefficient times the reciprocal Laplace exponent, directly
by the actual survival-scale identity. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (ψ : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X 0 e)
    (D : SpectrallyNegativeModel Ω P) (hDX : D.X = X)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W) (hW1 : 0 < W 0 1)
    (hPhi0 : Phi ψ 0 = 0) (hψ1 : 0 < ψ 1) :
    killedInfimumMoment P ν X e * ψ 1 = esscherDownCoefficient ψ 0 0 := by
  let μ := P.prod ν
  let J := fun p : Ω × E => pathInfAt X (e p.2) p.1
  let A := fun p : Ω × E => -J p
  have hJ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F X e 0 1 hX he
    zero_lt_one hDomain
  have hAm : AEMeasurable A μ := hJ.1.neg
  let Y := hAm.mk A
  have hEq : A =ᵐ[μ] Y := hAm.ae_eq_mk
  have hN : ∀ᵐ w ∂μ, 0 ≤ Y w := by
    filter_upwards [hEq,hJ.2] with w hw hn
    simpa only [←hw, A, neg_nonneg] using hn
  have hDr : DriftsToPositiveInfinity P X :=
    (hDomain.2.resolve_left (lt_irrefl (0 : ℝ))).2
  have hE : ∀ᵐ η ∂ν, e η = ⊤ :=
    (hDomain.1.resolve_right (fun hh => (lt_irrefl (0 : ℝ)) hh.1)).2
  have hBound : ∀ᵐ w ∂P, BddBelow (range (fun t => X t w)) := by
    filter_upwards [hX.1.cadlag_ae,hDr] with w hCad hD
    exact (Kyprianou.Ch09.McKean.compactAndDriftPathBounds (fun t => X t w)
      (fun t => (hCad t).1) (fun t => (hCad t).2)).2.1 hD
  obtain ⟨d,hd,hSurv⟩ := sourceSurvivalScaleFromPositiveDriftV1 Ω P D ψ W hψ hW
    (by simpa only [hDX] using hDr)
  have hCDF (a : ℝ) (ha : 0 ≤ a) :
      (μ {p | Y p ≤ a}).toReal = d * W 0 a := by
    have hSet : {p | Y p ≤ a} =ᵐ[μ] {p | NeverNegative D.X a p.1} := by
      filter_upwards [hEq,Measure.quasiMeasurePreserving_fst.ae hBound,
        Measure.quasiMeasurePreserving_snd.ae hE] with p hp hB hTop
      change (Y p ≤ a) = NeverNegative D.X a p.1
      have hj : J p = sInf (range (fun t => X t p.1)) := by
        have hTime : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ⊤} = univ := by
          ext t
          change ((t : WithTop ℝ≥0) ≤ ⊤) ↔ True
          exact iff_of_true le_top trivial
        simp only [J,pathInfAt,hTop,hTime,image_univ]
      rw [←hp,hDX]
      change (-J p ≤ a) = NeverNegative X a p.1
      rw [hj]
      apply propext
      constructor
      · intro h t _
        have ht := csInf_le hB (mem_range_self t : X t p.1 ∈ range (fun u => X u p.1))
        linarith
      · intro h
        have hLB : -a ≤ sInf (range (fun t => X t p.1)) := by
          apply le_csInf (range_nonempty _)
          rintro x ⟨t,rfl⟩
          by_cases ht : t = 0
          · simpa [ht,hX.1.start_zero] using neg_nonpos.mpr ha
          · have ht' : 0 < t := (pos_iff_ne_zero.mpr ht)
            have hS := h t ht'
            linarith
        linarith
    rw [measure_congr hSet]
    have hP : {p : Ω × E | NeverNegative D.X a p.1} = {w | NeverNegative D.X a w} ×ˢ (univ : Set E) := by
      ext p
      simp
    rw [hP,show μ = P.prod ν from rfl,Measure.prod_prod,measure_univ,mul_one]
    exact hSurv a ha
  have hEeq : killedInfimumMoment P ν X e = ∫ w, Real.exp (-Y w) ∂μ := by
    unfold killedInfimumMoment
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    simp [←hw,A,J]
  have hWeighted : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * (μ {w | Y w ≤ x}).toReal) =
      d * (ψ 1)⁻¹ := by
    have hh : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * (μ {w | Y w ≤ x}).toReal) =
        ∫ x in Ioi (0 : ℝ), d * (Real.exp (-x) * W 0 x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change Real.exp (-x) * (μ {w | Y w ≤ x}).toReal =
        d * (Real.exp (-x) * W 0 x)
      rw [hCDF x (mem_Ioi.mp hx).le]
      ring
    rw [hh,integral_const_mul]
    have h1 : Phi ψ 0 < (1 : ℝ) := by rw [hPhi0]; exact zero_lt_one
    simpa only [sub_zero,neg_one_mul] using
      congrArg (fun z : ℝ => d * z) ((hW 0 le_rfl).2.2.2.2.2 1 zero_le_one h1).2
  have hm : killedInfimumMoment P ν X e = d * (ψ 1)⁻¹ :=
    hEeq.trans ((cdfLaplaceAtOne μ Y (hAm.measurable_mk : Measurable Y) hN).trans hWeighted)
  have hClock (w : Ω) : tauMinus D.X (-1) w = tauMinus (shifted D.X 1) 0 w := by
    unfold tauMinus shifted
    congr 1
    ext t
    constructor <;> rintro ⟨u,hu,hus,huX⟩ <;> exact ⟨u,hu,hus,by linarith⟩
  have hPayoff : (∫ w, downEsscherPayoff D.X 0 0 1 w ∂P) = downExpectation P D.X 0 1 := by
    unfold downExpectation
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      unfold downEsscherPayoff discountedAt
      rw [hClock]
      generalize hT : tauMinus (shifted D.X 1) 0 w = T
      cases T <;> simp [hT]
  have hDown := (source_result81_one_sided_passage Ω P D ψ hψ W hW).2.1 1 d hd
  have hψ0 : ψ 0 = 0 := by
    have hp := (hψ 0 1 le_rfl zero_lt_one).2
    change ψ 0 = Real.log (∫ w, Real.exp (0 * D.X 1 w) ∂P) /
      ((1 : ℝ≥0) : ℝ) at hp
    simpa using hp
  have hEss := (part_exercise8_7_ii_v2 Ω P D ψ W hψ hW 1 0 0 zero_lt_one le_rfl le_rfl).1
  rw [hPayoff,hDown,hψ0] at hEss
  have hCoe : esscherDownCoefficient ψ 0 0 = d := by
    apply mul_right_cancel₀ hW1.ne'
    simp only [zero_mul,Real.exp_zero,one_mul,Zscale,sub_zero,add_zero,tiltedScale,
      neg_zero] at hEss
    linarith
  rw [hm,hCoe,mul_assoc,inv_mul_cancel₀ hψ1.ne',mul_one]
