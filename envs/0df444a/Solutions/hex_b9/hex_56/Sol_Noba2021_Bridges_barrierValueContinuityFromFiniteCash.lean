-- Prove2me | solution 1 for Noba2021.Bridges.barrierValueContinuityFromFiniteCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:17.194674+00:00
-- url     : https://prove2.me/submissions/07dc5564-cb31-4bb2-a5d9-26747b6dd369

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_af.hex_74.Thm_Noba2021_Bridges_barrierValueOutside
import Theorems.hex_94.hex_db.Thm_Noba2021_Bridges_barrierValueLipschitzWithin
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (hq : 0 ≤ q) (ha : Eligible M a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    Continuous (v M q β a) ∧
      (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
      (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by
  have hout := Noba2021.Bridges.barrierValueOutside P F M q a β ha hF
  have ha0 : 0 ≤ a := ha.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  have hc : ContinuousOn (v M q β a) (Icc 0 a) := by
    rcases ha with h | h
    · exact (Noba2021.Bridges.barrierValueLipschitzWithin P F M q a β hq h hF).continuousOn
    · obtain ⟨rfl,_⟩ := h
      rw [Icc_self]
      exact continuousOn_singleton _ _
  let clip (x : ℝ) := min a (max 0 x)
  have hm (x : ℝ) : clip x ∈ Icc 0 a := ⟨le_min ha0 (le_max_left _ _),min_le_left _ _⟩
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hvc : Continuous (fun x => v M q β a (clip x)) :=
    hc.comp_continuous hclip hm
  have hg : Continuous (fun x => v M q β a (clip x)+max 0 (x-a)-β*max 0 (-x)) :=
    (hvc.add (continuous_const.max (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (continuous_const.max continuous_id.neg))
  have he (x : ℝ) : v M q β a x = v M q β a (clip x)+max 0 (x-a)-β*max 0 (-x) := by
    by_cases h : x ≤ 0
    · rw [hout.2 x h]
      have h' : x-a ≤ 0 := by linarith
      simp only [clip,max_eq_left h,min_eq_right ha0,max_eq_left h',max_eq_right (neg_nonneg.mpr h)]
      ring
    · have hp : 0 ≤ x := (lt_of_not_ge h).le
      by_cases hj : a ≤ x
      · rw [hout.1 x hj]
        simp only [clip,max_eq_right hp,min_eq_left hj,max_eq_right (sub_nonneg.mpr hj),
          max_eq_left (neg_nonpos.mpr hp)]
        ring
      · have hk : x ≤ a := (lt_of_not_ge hj).le
        simp [clip,max_eq_right hp,min_eq_right hk,max_eq_left (sub_nonpos.mpr hk),
          max_eq_left (neg_nonpos.mpr hp)]
  exact ⟨hg.congr (fun x => (he x).symm),hout⟩
