-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:25:28.981581+00:00
-- url     : https://prove2.me/submissions/270b4033-c6b9-4411-8dbc-ea4ae3f37ec6

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    η univ < ⊤ ∧ η (Ici 0) = 0 ∧
      ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.jumpTail η x =
        LoeffenRenaud2010.jumpTail ν (x+δ) := by
  let μ := ν.restrict (Iio (-δ))
  let η := μ.map (fun y => y+δ)
  have hm : Measurable (fun y : ℝ => y+δ) := measurable_id.add_const _
  have hFin : ν (Iio (-δ)) < ⊤ := by
    let l := ENNReal.ofReal (min 1 (δ^2))
    have hl : l ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos hδ))).ne'
    have hle : l * ν (Iio (-δ)) ≤ ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν := by
      calc
        _ = ∫⁻ _ : ℝ in Iio (-δ), l ∂ν := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ y : ℝ in Iio (-δ), ENNReal.ofReal (min 1 (y^2)) ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := -δ))] with y hy
          apply ENNReal.ofReal_le_ofReal
          refine min_le_min le_rfl ?_
          change y < -δ at hy
          nlinarith [mul_nonneg (show 0 ≤ -y-δ by linarith) (show 0 ≤ -y+δ by linarith)]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    by_contra! h
    rw [top_unique h,ENNReal.mul_top hl] at hle
    exact hν.not_ge hle
  have hη : η univ < ⊤ := by
    rw [show η = μ.map (fun y => y+δ) from rfl, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,show μ univ = ν (Iio (-δ)) from Measure.restrict_apply_univ _]
    exact hFin
  have hη0 : η (Ici 0) = 0 := by
    rw [show η = μ.map (fun y => y+δ) from rfl,Measure.map_apply hm measurableSet_Ici]
    have hpre : (fun y : ℝ => y+δ) ⁻¹' Ici 0 = Ici (-δ) := by
      ext y
      change 0 ≤ y+δ ↔ -δ ≤ y
      constructor <;> intro hy <;> linarith
    rw [hpre,show μ = ν.restrict (Iio (-δ)) from rfl,
      Measure.restrict_apply measurableSet_Ici, Ici_inter_Iio, Ico_self, measure_empty]
  refine ⟨hη,hη0,?_⟩
  intro x hx
  have hpre : (fun y : ℝ => y+δ) ⁻¹' Iio (-x) = Iio (-(x+δ)) := by
    ext y
    change y+δ < -x ↔ y < -(x+δ)
    constructor <;> intro hy <;> linarith
  unfold LoeffenRenaud2010.jumpTail
  rw [Measure.map_apply hm measurableSet_Iio,hpre,
    Measure.restrict_apply measurableSet_Iio,
    inter_eq_left.mpr (Iio_subset_Iio (by linarith))]
