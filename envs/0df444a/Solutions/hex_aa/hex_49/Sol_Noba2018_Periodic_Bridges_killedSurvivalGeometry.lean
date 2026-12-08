-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedSurvivalGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:48.798421+00:00
-- url     : https://prove2.me/submissions/aa1cf083-9136-4a1c-9375-75d1602c13a9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Tactic
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    (∀ w : Ω, Monotone (fun y : ℝ => tauMinus (shifted L.X y) 0 w)) ∧
    (∀ w : Ω, ∀ y > 0, 0 < tauMinus (shifted L.X y) 0 w) ∧
    (∀ w : Ω, ∀ y ≥ 0, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < tauMinus (shifted L.X y) 0 w → 0 ≤ y+L.X t w) := by
  refine ⟨?_,?_,?_⟩
  · intro w a b hab
    unfold tauMinus
    apply sInf_le_sInf
    rintro z ⟨u,hu,huz,hb⟩
    refine ⟨u,hu,huz,?_⟩
    change b+L.X u w < 0 at hb
    change a+L.X u w < 0
    linarith
  · intro w y hy
    have H := L.rightCont w 0
    have hU : Ici (0:ℝ≥0) = univ := by ext t; simp
    rw [hU,continuousWithinAt_univ] at H
    obtain ⟨δ,hδ,hC⟩ := Metric.continuousAt_iff.mp H y hy
    let d := δ.toNNReal
    have hd : (0:ℝ≥0) < d := Real.toNNReal_pos.mpr hδ
    have hD : (0 : WithTop ℝ≥0) < (d : WithTop ℝ≥0) := by exact_mod_cast hd
    refine hD.trans_le (le_sInf ?_)
    rintro z ⟨u,hu,rfl,hYu⟩
    by_contra! hdu
    have hUδ : (u:ℝ) < δ := by
      have hh : u < d := by exact_mod_cast hdu
      exact (show (u:ℝ) < (d:ℝ) from hh).trans_eq (Real.coe_toNNReal _ hδ.le)
    have hDist : dist u (0:ℝ≥0) < δ := by
      change dist (u:ℝ) ((0:ℝ≥0):ℝ) < δ
      simpa only [NNReal.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg u)] using hUδ
    have hX := hC hDist
    rw [L.X_zero, Real.dist_eq, sub_zero] at hX
    change y+L.X u w < 0 at hYu
    linarith [neg_le_abs (L.X u w)]
  · intro w y hy t ht
    by_cases h : t = 0
    · simpa only [h, L.X_zero, add_zero] using hy
    by_contra! hX
    have H : tauMinus (shifted L.X y) 0 w ≤ (t : WithTop ℝ≥0) := by
      apply sInf_le
      exact ⟨t,lt_of_le_of_ne zero_le (Ne.symm h),rfl,hX⟩
    exact (not_lt_of_ge H) ht
