-- Prove2me | solution 1 for KLP2012.Bridges.hjbFromIdentities
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:20:22.623364+00:00
-- url     : https://prove2.me/submissions/f2a1bff9-8664-4b8f-b718-89562bab466c

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b : ℝ) (hδ : 0<δ) (hb : 0≤b) (v : ℝ → ℝ)
    (hI : generatorIdentities X q δ b v) :
    generatorHJB X q δ v ↔ derivativeCondition b v := by
  constructor
  · intro h
    refine ⟨fun x hx hxb=>?_,fun x hbx=>?_⟩
    · have H := h x hx δ hδ.le le_rfl
      have hV := hI.1 x hx hxb
      have hP : δ*(1-deriv v x)≤0 := by nlinarith only [H,hV]
      have H' := nonpos_of_mul_nonpos_right hP hδ
      linarith
    · have H := h x (hb.trans_lt hbx) 0 le_rfl hδ.le
      have hV := hI.2 x hbx
      have hP : δ*(deriv v x-1)≤0 := by nlinarith only [H,hV]
      have H' := nonpos_of_mul_nonpos_right hP hδ
      linarith
  · intro h x hx l hl hlδ
    by_cases hxb : x≤b
    · have hV := hI.1 x hx hxb
      have hD := h.1 x hx hxb
      nlinarith only [hV,mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hD)]
    · have hbx := lt_of_not_ge hxb
      have hV := hI.2 x hbx
      have hD := h.2 x hbx
      nlinarith only [hV,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlδ) (sub_nonneg.mpr hD)]
