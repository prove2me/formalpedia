-- Prove2me | solution 1 for Mata2024.Bridges.rawMeasurableDrawdownEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:56.858041+00:00
-- url     : https://prove2.me/submissions/d9b2ba31-3ac8-4b52-ac10-315b00449b34

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_92.Thm_Noba2021_Bridges_rationalPathRunningSup
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ G : (ℝ≥0→ℝ)×ℝ≥0 → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → ∀ t,
        G (p,t)=LevyExtrema.SBA.runSup p t-p t := by
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let S (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
    (⨆ r : ℚ, ENNReal.ofReal (max 0 (p (min t (Real.toNNReal (r:ℝ)))))).toReal
  let T (z : (ℝ≥0→ℝ)×ℝ≥0) : ℝ :=
    (⨆ r : ℚ, ENNReal.ofReal (max 0 (E (z.1,min z.2 (Real.toNNReal (r:ℝ)))))).toReal
  have hmT : Measurable T := ENNReal.measurable_toReal.comp
    (Measurable.iSup fun r => ENNReal.measurable_ofReal.comp
      (measurable_const.max (hmE.comp (measurable_fst.prodMk
        (measurable_snd.min measurable_const)))))
  refine ⟨fun z => T z-E z,hmT.sub hmE,?_⟩
  intro p hP h0 t
  have he (u : ℝ≥0) : E (p,u)=p u := hE p (fun v => (hP v).1) u
  simp only [T,he]
  change S p t-p t = _
  congr 1
  let V (t : ℝ≥0) := max 0 (p t)
  obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound p hP t
  have hV : BddAbove ((fun s => |V s|) '' Icc 0 t) := by
    refine ⟨B,?_⟩
    rintro s ⟨r,hr,rfl⟩
    change |max 0 (p r)| ≤ B
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hB ((le_abs_self _).trans (h r hr.2))
  have hSup := Noba2021.Bridges.rationalPathRunningSup V t
    (fun r => continuousWithinAt_const.max ((hP r).1)) hV
  have h₀ (s : ℝ≥0) : |V s| = V s := abs_of_nonneg (le_max_left _ _)
  change (⨆ r : ℚ, ENNReal.ofReal (V (min t (Real.toNNReal (r:ℝ))))).toReal = _
  simp only [h₀] at hSup
  rw [hSup]
  have hBP : BddAbove (p '' Icc 0 t) :=
    ⟨B,fun _ ⟨r,hr,e⟩ => e ▸ (le_abs_self _).trans (h r hr.2)⟩
  change sSup (V '' Icc 0 t) = sSup (p '' Icc 0 t)
  apply le_antisymm
  · apply csSup_le (show (V '' Icc 0 t).Nonempty from ⟨V 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
    rintro s ⟨r,hr,rfl⟩
    have hh := le_csSup hBP ⟨0,⟨bot_le,bot_le⟩,rfl⟩
    rw [h0] at hh
    exact max_le hh (le_csSup hBP ⟨r,hr,rfl⟩)
  · apply csSup_le (show (p '' Icc 0 t).Nonempty from ⟨p 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
    rintro s ⟨r,hr,rfl⟩
    have hh : BddAbove (V '' Icc 0 t) := by simpa only [h₀] using hV
    exact (le_max_right 0 (p r)).trans (le_csSup hh ⟨r,hr,rfl⟩)
