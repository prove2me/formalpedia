-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exitBudgetUsingDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:44.497678+00:00
-- url     : https://prove2.me/submissions/5f4f0012-e109-4032-9402-f676f033cc7e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_99.Thm_RefractedLevy2010_Bridges_discountedClockBudget

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (g : ℝ → ℝ) (hg : HasDensity P U q T g) (hI : Integrable g volume) :
    exitValue P q T Set.univ = 1-q*(∫ y,g y) := by
  let E (ω : Ω) := if T ω < ⊤ then Real.exp (-q*(T ω).toReal) else 0
  have hEeq : exitValue P q T univ = ∫ ω,E ω ∂P := by
    unfold exitValue
    simp only [E,mem_univ,true_and]
  have hEm : Measurable E := ((measurable_const.mul hT.ennreal_toReal).exp).ite
    (measurableSet_lt hT measurable_const) measurable_const
  have hEb (ω : Ω) : 0 ≤ E ω ∧ E ω ≤ 1 := by
    dsimp only [E]
    split
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hEi : Integrable E P := (integrable_const (1 : ℝ)).mono' hEm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hEb ω).1] using (hEb ω).2)
  have hx : exitValue P q T Set.univ ≤ 1 := by
    rw [hEeq]
    calc
      _ ≤ ∫ _ : Ω,(1 : ℝ) ∂P := integral_mono hEi (integrable_const _) (fun ω => (hEb ω).2)
      _ = 1 := by simp
  have hL : occupation P U q T Set.univ = ENNReal.ofReal ((1-exitValue P q T Set.univ)/q) := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal ((1-E ω)/q) ∂P := by
        unfold occupation
        apply lintegral_congr
        intro ω
        simp only [mem_univ,true_and]
        exact Bridges.discountedClockBudget q hq (T ω)
      _ = _ := by
        have hi : Integrable (fun ω => (1-E ω)/q) P := ((integrable_const (1 : ℝ)).sub hEi).div_const q
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun ω => div_nonneg (sub_nonneg.mpr (hEb ω).2) hq.le),hEeq,integral_div]
        have hh : (∫ ω,1-E ω ∂P) = 1-∫ ω,E ω ∂P := by
          simpa using (integral_sub (integrable_const (1 : ℝ)) hEi)
        rw [hh]
  have hR : occupation P U q T Set.univ = ENNReal.ofReal (∫ y,g y) := by
    rw [hg.2.2 _ MeasurableSet.univ,Measure.restrict_univ,ofReal_integral_eq_lintegral_ofReal hI hg.2.1]
  have hEq := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (sub_nonneg.mpr hx) hq.le)
    (integral_nonneg_of_ae hg.2.1)).mp (hL.symm.trans hR)
  have hh := (div_eq_iff hq.ne').mp hEq
  linarith
