-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:11.981692+00:00
-- url     : https://prove2.me/submissions/8d180344-9707-4e2c-9adb-0b040525ccb2

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
import Theorems.hex_4a.hex_26.Thm_Kyprianou_Ch10_Grey_cumulant_unbounded_on_negative_mechanism_tail
import Theorems.hex_8d.hex_9d.Thm_Kyprianou_Ch10_Grey_zero_probability_of_unbounded_cumulant
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_99.hex_9a.Thm_Kyprianou_Ch10_Grey_cumulant_unbounded_when_grey_tail_diverges
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (extinctionProbability GreyAtInfinity)

theorem solution : Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T _ hM hCd hY hk
  have hY' := hY
  obtain ⟨u,hu,hL⟩ := hY
  have hExt (x : Time) := actual_finite_extinction_equals_integer_zero_supremum Y T hM hCd hY' x
  have hzero (x : Time) (hx : 0 < x) (hHuge : ∀ t : Time, Tendsto (u (t : ℝ)) atTop atTop) :
      extinctionProbability Y x = 0 := by
    rw [hExt]
    apply bot_unique
    apply iSup_le
    intro n
    let t : Time := (n : Time) + 1
    exact (zero_probability_of_unbounded_cumulant Y (u (t : ℝ)) x t hx
      (fun θ => (hu.2 _ t.coe_nonneg θ).1) (hL x t) (hHuge t)).le
  refine ⟨fun hn x hx => hzero x hx (cumulant_unbounded_on_negative_mechanism_tail T u hu hn),?_⟩
  intro hg
  have hformula (hG : GreyAtInfinity T) (x : Time) :=
    grey_actual_extinction_probability_formula Y T hM hCd hY' hk hg hG x
  have hpositive (hG : GreyAtInfinity T) (x : Time) : 0 < extinctionProbability Y x := by
    obtain ⟨r,_,hroot,_⟩ := largest_mechanism_root_exists_and_tail_positive T hk hg
    rw [hformula hG x,hroot,Immigration.expNegExtended,
      if_neg (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  refine ⟨⟨?_,fun hG => ⟨1,zero_lt_one,hpositive hG 1⟩⟩,
    fun hG => ⟨fun x _ => hpositive hG x, fun x _ => hformula hG x⟩⟩
  rintro ⟨x,hx,hxp⟩
  by_contra hG
  have hψ := (branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
  have hGrow := hg.comp Real.tendsto_toNNReal_atTop
  have hB := eventually_atTop.mp (hGrow.eventually_gt_atTop 0)
  exact hxp.ne' (hzero x hx (cumulant_unbounded_when_grey_tail_diverges T u hu hψ hB hG))
