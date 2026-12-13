-- Prove2me | solution 1 for RefractedLevy2010.Bridges.zeroOccupationClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:29.570535+00:00
-- url     : https://prove2.me/submissions/c9b4248b-fb59-453b-b56b-460b862c3818

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_99.Thm_RefractedLevy2010_Bridges_discountedClockBudget

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q) (T : Ω → ℝ≥0∞)
    (hT : Measurable T) (hO : occupation P U q T univ = 0) :
    T =ᵐ[P] 0 := by
  let E (ω : Ω) := if T ω < ⊤ then Real.exp (-q*(T ω).toReal) else 0
  let F (ω : Ω) := ENNReal.ofReal ((1-E ω)/q)
  have hEm : Measurable E := ((measurable_const.mul hT.ennreal_toReal).exp).ite
    (measurableSet_lt hT measurable_const) measurable_const
  have hFm : Measurable F := ((measurable_const.sub hEm).div_const q).ennreal_ofReal
  have hZ : (∫⁻ ω,F ω ∂P) = 0 := by
    rw [← hO]
    unfold occupation
    apply lintegral_congr
    intro ω
    simpa only [mem_univ,true_and,F,E] using (Bridges.discountedClockBudget q hq (T ω)).symm
  filter_upwards [(lintegral_eq_zero_iff hFm).mp hZ] with ω hω
  by_contra H
  have hp : 0 < (1-E ω)/q := by
    apply div_pos _ hq
    by_cases h : T ω < ⊤
    · have h' : 0 < (T ω).toReal := ENNReal.toReal_pos H h.ne
      dsimp [E]
      rw [if_pos h]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) h'))
    · simp [E,h]
  have he : ENNReal.ofReal ((1-E ω)/q) = 0 := hω
  exact (ENNReal.ofReal_pos.mpr hp).ne' he
