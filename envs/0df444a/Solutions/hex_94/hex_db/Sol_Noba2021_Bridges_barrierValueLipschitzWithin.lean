-- Prove2me | solution 1 for Noba2021.Bridges.barrierValueLipschitzWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:45:43.890198+00:00
-- url     : https://prove2.me/submissions/12be361c-9ab4-4a26-aaeb-8a715bdfc214

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_d9.hex_01.Thm_Noba2021_Bridges_cashDifferenceExpectedBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    LipschitzOnWith (Real.toNNReal (1+|β|)) (v M q β a) (Icc 0 a) := by
  have hb (x y : ℝ) (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 a) (hxy : x ≤ y) :
      |v M q β a y - v M q β a x| ≤ (1+|β|)*(y-x) := by
    let e := y-x
    have he : 0 ≤ e := sub_nonneg.mpr hxy
    have hxe : x+e = y := by dsimp [e]; ring
    let π := barrier M a x
    let ρ := barrier M a y
    have hp := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
    have hr := (Noba2021.reflection_exists P F M a y (Or.inl ha)).1
    have hpert := Noba2021.reserve_perturbation P F M a x e ha hx.1 he (hxe ▸ hy.2)
    dsimp only at hpert
    rw [hxe] at hpert
    have hdl : dividendNPV P q π ≤ dividendNPV P q ρ ∧
        dividendNPV P q ρ ≤ dividendNPV P q π + ENNReal.ofReal e := by
      apply Noba2021.Bridges.cashDifferenceExpectedBound P ρ.L π.L q e hq
      filter_upwards [hp.1.2.2,hr.1.2.2,hpert] with ω ho hp hp'
      exact ⟨ho.1,ho.2.2.1,hp.2.2.2.2.1,ho.2.2.2.2.1,hp'.1,fun t => (hp'.2.2 t).1⟩
    have hdr : injectionNPV P q ρ ≤ injectionNPV P q π ∧
        injectionNPV P q π ≤ injectionNPV P q ρ + ENNReal.ofReal e := by
      apply Noba2021.Bridges.cashDifferenceExpectedBound P π.R ρ.R q e hq
      filter_upwards [hp.1.2.2,hr.1.2.2,hpert] with ω ho hp hp'
      exact ⟨hp.2.1,hp.2.2.2.1,ho.2.2.2.2.2,hp.2.2.2.2.2,hp'.2.1,fun t => (hp'.2.2 t).2.1⟩
    have hl : VL M q x a ≤ VL M q y a := ENNReal.toReal_mono (hF y hy).1.ne hdl.1
    have hrl : VR M q y a ≤ VR M q x a := ENNReal.toReal_mono (hF x hx).2.ne hdr.1
    have hw (A B : ℝ≥0∞) (hf : B ≠ ⊤) (hh : A ≤ B + ENNReal.ofReal e) :
        A.toReal ≤ B.toReal + e := by
      have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) hh
      simpa only [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he] using hh'
    have hL : VL M q y a - VL M q x a ≤ e := by
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm,VL,VR,π,ρ] using hw _ _ (hF x hx).1.ne hdl.2)
    have hR : VR M q x a - VR M q y a ≤ e := by
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm,VL,VR,π,ρ] using hw _ _ (hF y hy).2.ne hdr.2)
    have hv : v M q β a y - v M q β a x = (VL M q y a-VL M q x a) +
        β*(VR M q x a-VR M q y a) := by unfold v; ring
    rw [hv]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hrl)]
    exact (add_le_add hL (mul_le_mul_of_nonneg_left hR (abs_nonneg β))).trans (by dsimp [e]; ring_nf; rfl)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (v M q β a x),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hb x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hb y x hy hx hyx
