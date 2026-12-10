-- Prove2me | solution 1 for Mata2024.Bridges.exponentialSurvivalOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:37:53.766504+00:00
-- url     : https://prove2.me/submissions/2b5b4147-e540-4a1d-a58d-987b227377a2

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω→ℝ≥0∞) (hmT : Measurable T) (α rate : ℝ) (hα : 0 < α) (hRate : 0 ≤ rate)
    (hT : ∀ t : ℝ≥0, P {ω | (t:ℝ≥0∞)<T ω} = ENNReal.ofReal (Real.exp (-((t:ℝ)*rate)))) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:ℝ≥0∞)<T ω then Real.exp (-α*t) else 0 ∂volume ∂P) = 1/(α+rate) := by
  let μ := volume.restrict (Ici (0:ℝ))
  let G (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞) < T z.1 then Real.exp (-α*z.2) else 0
  have hmD : Measurable (fun t : ℝ => Real.exp (-α*t)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hmG : Measurable G := Measurable.ite
    (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd))
      (hmT.comp measurable_fst)) (hmD.comp measurable_snd) measurable_const
  have hD : IntegrableOn (fun t : ℝ => Real.exp (-α*t)) (Ici (0:ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
  have hG : Integrable G (P.prod μ) := (hD.comp_snd P).mono' hmG.aestronglyMeasurable
    (ae_of_all _ (fun z => by
      unfold G
      rw [Real.norm_eq_abs]
      split_ifs
      · exact (abs_of_nonneg (Real.exp_nonneg _)).le
      · exact (abs_zero.trans_le (Real.exp_nonneg _))))
  change (∫ ω,∫ t,G (ω,t) ∂μ ∂P) = _
  rw [← integral_prod _ hG,integral_prod_symm _ hG]
  have hEval : ∀ᵐ t : ℝ ∂μ, (∫ ω,G (ω,t) ∂P) = Real.exp (-(α+rate)*t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t ht
    let B : Set Ω := {ω | (t.toNNReal:ℝ≥0∞)<T ω}
    have hmB : MeasurableSet B := measurableSet_lt measurable_const hmT
    have H : (fun ω => G (ω,t)) = B.indicator (fun _ => Real.exp (-α*t)) := by
      ext ω
      by_cases h : ω ∈ B <;> simp [G,B,indicator_apply] at h ⊢ <;> simp [h]
    have h := hT t.toNNReal
    rw [Real.coe_toNNReal _ ht] at h
    change P B = _ at h
    rw [H,integral_indicator hmB,setIntegral_const,smul_eq_mul,measureReal_def,h,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hEval]
  have hpos : 0 < α+rate := add_pos_of_pos_of_nonneg hα hRate
  change (∫ t in Ici (0:ℝ),Real.exp (-(α+rate)*t)) = _
  rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr hpos)]
  field_simp [hpos.ne']
  ring_nf
  simp
