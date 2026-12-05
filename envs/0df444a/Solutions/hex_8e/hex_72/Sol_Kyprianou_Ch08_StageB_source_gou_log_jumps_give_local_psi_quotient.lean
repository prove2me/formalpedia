-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_log_jumps_give_local_psi_quotient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:45:39.276189+00:00
-- url     : https://prove2.me/submissions/bd9abed4-3edf-4886-94d1-639cc81b8b96

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_63.hex_f0.Thm_Kyprianou_Ch08_StageB_reflected_negative_jump_moment_data
import Theorems.hex_bb.hex_38.Thm_Kyprianou_Ch08_StageB_local_integrability_of_split_negative_levy_exponent

open MeasureTheory Set Filter Kyprianou.Ch08
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hLog : GOUHasLogJumpIntegrability D.triplet.levyMeasure) :
    ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v / v) volume 0 u := by
  let PiM := D.triplet.levyMeasure
  let S := Ioo (-1 : ℝ) 0
  let L := Iic (-1 : ℝ)
  let f := fun b : ℝ => -b
  let Js := (PiM.restrict S).map f
  let Jl := (PiM.restrict L).map f
  have hData := Kyprianou.Ch08.StageB.reflected_negative_jump_moment_data
    PiM D.triplet.levyMeasure_isLevyMeasure hLog
  obtain ⟨hSf,hLf,hSn,hSq,hLn,hLg⟩ := hData
  letI : SigmaFinite Js := hSf
  letI : IsFiniteMeasure Jl := hLf
  have hf : Measurable f := measurable_id.neg
  have hS : ∀ᵐ z ∂PiM.restrict S, z ∈ S := ae_restrict_mem measurableSet_Ioo
  have hL : ∀ᵐ z ∂PiM.restrict L, z ∈ L := ae_restrict_mem measurableSet_Iic
  have hMeasSq : Measurable (fun b : ℝ => b^2) := by fun_prop
  have hSq0 : Integrable (fun z : ℝ => z^2) (PiM.restrict S) := by
    have h := (integrable_map_measure hMeasSq.aestronglyMeasurable hf.aemeasurable).mp hSq
    change Integrable (fun z : ℝ => (-z)^2) (PiM.restrict S) at h
    simpa only [neg_sq] using h
  have hPiM : PiM.restrict (Iio 0) = PiM := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change PiM ((Iio (0 : ℝ))ᶜ) = 0
    rw [compl_Iio]
    exact D.negativeJumps
  have hSet : S ∪ L = Iio 0 := by
    ext z
    change ((-1 < z ∧ z < 0) ∨ z ≤ -1) ↔ z < 0
    constructor
    · rintro (⟨_,h⟩|h)
      · exact h
      · linarith
    · intro h
      by_cases hh : -1 < z
      · exact Or.inl ⟨hh,h⟩
      · exact Or.inr (not_lt.mp hh)
  have hdis : Disjoint S L :=
    disjoint_left.2 fun _ hs hl => (not_lt_of_ge hl) hs.1
  refine Kyprianou.Ch08.StageB.local_integrability_of_split_negative_levy_exponent ψ
    D.triplet.drift (D.gaussianCoefficient^2/2) Js Jl hSn hSq hLn hLg ?_
  intro v hv
  let Q := fun z : ℝ => Real.exp (v*z) - 1 - (if -1<z then v*z else 0)
  let Qs := fun b : ℝ => Real.exp (-b*v)-1+b*v
  let Ql := fun b : ℝ => 1-Real.exp (-b*v)
  have hQm : Measurable Q := by
    dsimp [Q]
    apply (show Measurable (fun z : ℝ => Real.exp (v*z)-1) by fun_prop).sub
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hQp (b : ℝ) (hb : 0 ≤ b) : 0 ≤ Qs b ∧ Qs b ≤ (b*v)^2 := by
    have hBV : 0 ≤ b*v := mul_nonneg hb hv.le
    have hE1 : 0 ≤ Qs b := by dsimp [Qs]; linarith [Real.add_one_le_exp (-b*v)]
    refine ⟨hE1,?_⟩
    by_cases h : b*v ≤ 1
    · have hv' : |(-b*v)| ≤ 1 := by
        rw [neg_mul, abs_neg, abs_of_nonneg hBV]
        exact h
      have hh := Real.abs_exp_sub_one_sub_id_le hv'
      have hh' : 0 ≤ Real.exp (-b*v)-1-(-b*v) := by dsimp [Qs] at hE1; linarith
      rw [abs_of_nonneg hh', neg_mul, neg_sq] at hh
      dsimp [Qs]
      rw [neg_mul]
      linarith
    · have he := Real.exp_le_one_iff.mpr (show -b*v ≤ 0 by linarith)
      have hbV : 1 ≤ b*v := le_of_lt (not_le.mp h)
      have hh : b*v ≤ (b*v)^2 := by nlinarith [mul_nonneg hBV (sub_nonneg.mpr hbV)]
      dsimp [Qs]
      linarith
  have hQSa (z : ℝ) (hz : z ∈ S) : Q z = Qs (f z) := by
    have hz' : -1 < z := hz.1
    dsimp [Q,Qs,f]
    rw [if_pos hz']
    rw [neg_neg, mul_comm v z]
    ring
  have hQLa (z : ℝ) (hz : z ∈ L) : Q z = -Ql (f z) := by
    have hz' : z ≤ -1 := hz
    dsimp [Q,Ql,f]
    rw [if_neg (not_lt.mpr hz'), neg_neg, mul_comm v z]
    ring
  have hQIs : IntegrableOn Q S PiM :=
    (hSq0.const_mul (v^2)).mono_nonneg hQm.aestronglyMeasurable
      (hS.mono fun z hz => by
        rw [hQSa z hz]
        exact (hQp (f z) (neg_nonneg.mpr hz.2.le)).1)
      (hS.mono fun z hz => by
        rw [hQSa z hz]
        have h := (hQp (f z) (neg_nonneg.mpr hz.2.le)).2
        dsimp [f] at h
        simpa only [neg_mul, neg_sq, mul_pow, mul_comm] using h)
  have hQIl : IntegrableOn Q L PiM := by
    haveI : IsFiniteMeasure (PiM.restrict L) := by
      constructor
      rw [Measure.restrict_apply_univ]
      have hM : Jl univ < ⊤ := measure_lt_top Jl univ
      simpa only [Jl, Measure.map_apply hf MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ] using hM
    apply (integrable_const (1 : ℝ)).mono' hQm.aestronglyMeasurable
    filter_upwards [hL] with z hz
    have hz' : z ≤ -1 := hz
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hv.le (by linarith : z ≤ 0))
    dsimp [Q]
    simp only [if_neg (not_lt.mpr hz'), sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [Real.exp_nonneg (v*z)]
  have hSplit : (∫ z, Q z ∂PiM) = (∫ b, Qs b ∂Js) - ∫ b, Ql b ∂Jl := by
    have hMs : Measurable Qs := by dsimp [Qs]; fun_prop
    have hMl : Measurable Ql := by dsimp [Ql]; fun_prop
    change _ = (∫ b, Qs b ∂(PiM.restrict S).map f) - ∫ b, Ql b ∂(PiM.restrict L).map f
    rw [integral_map hf.aemeasurable hMs.aestronglyMeasurable,
      integral_map hf.aemeasurable hMl.aestronglyMeasurable]
    calc
      _ = (∫ z, Q z ∂PiM.restrict S) + ∫ z, Q z ∂PiM.restrict L := by
        rw [← setIntegral_union hdis measurableSet_Iic hQIs hQIl, hSet, hPiM]
      _ = _ := by
        rw [integral_congr_ae (hS.mono hQSa), integral_congr_ae (hL.mono hQLa),
          integral_neg, sub_eq_add_neg]
  have hM := (Kyprianou.Ch08.StageB.source_result81_law_positive_mgf Ω P D 1 v hv.le).2
  have he := (hψ v 1 hv.le zero_lt_one).2
  change ψ v = Real.log (∫ w, Real.exp (v*D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at he
  rw [hM] at he
  simp only [NNReal.coe_one, one_mul, div_one, Real.log_exp, tripletLaplace, neg_neg] at he
  change ψ v = D.triplet.drift*v + D.gaussianCoefficient^2*v^2/2 + ∫ z, Q z ∂PiM at he
  rw [hSplit] at he
  change ψ v = D.triplet.drift*v + (D.gaussianCoefficient^2/2)*v^2 +
    (∫ b, Qs b ∂Js) - ∫ b, Ql b ∂Jl
  linarith
