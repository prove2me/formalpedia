-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_activity_first_jump_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:20:54.763205+00:00
-- url     : https://prove2.me/submissions/2e0cb224-cedb-41ff-92f5-76718fe9ec5f

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ)
    (hmean : LoeffenRenaud2010.finiteMean ν) (hν : ν (Iio (0 : ℝ)) < ⊤) :
    IntegrableOn (fun y : ℝ => y) (Iio 0) ν := by
  have hfarNeg : IntegrableOn (fun y : ℝ => -y) (Iic (-1 : ℝ)) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable measurable_id.neg.aestronglyMeasurable ?_).mp hmean.ne
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iic (a := (-1 : ℝ)))] with y hy
    exact neg_nonneg.mpr (hy.trans (by norm_num))
  have hfar : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) ν := by
    have h := hfarNeg.neg
    change IntegrableOn (fun y : ℝ => -(-y)) (Iic (-1 : ℝ)) ν at h
    simpa only [neg_neg] using h
  have hs : ν (Ioo (-1 : ℝ) 0) ≠ ⊤ :=
    ((measure_mono (Ioo_subset_Iio_self : Ioo (-1 : ℝ) 0 ⊆ Iio 0)).trans_lt hν).ne
  have hnear : IntegrableOn (fun y : ℝ => y) (Ioo (-1 : ℝ) 0) ν := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1 : ℝ) 0) ν := integrableOn_const hs
    refine hc.mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))] with y hy
    rw [Real.norm_eq_abs,abs_of_neg hy.2]
    linarith [hy.1]
  have hSet : Iic (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 = Iio 0 := by
    ext y
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    constructor
    · rintro (ha | ha)
      · linarith
      · exact ha.2
    · intro hy
      exact (le_or_gt y (-1)).imp_right fun h => ⟨h,hy⟩
  rw [← hSet,integrableOn_union]
  exact ⟨hfar,hnear⟩
