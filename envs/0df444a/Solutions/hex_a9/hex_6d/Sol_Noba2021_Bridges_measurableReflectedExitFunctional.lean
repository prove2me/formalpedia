-- Prove2me | solution 1 for Noba2021.Bridges.measurableReflectedExitFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:38:26.567689+00:00
-- url     : https://prove2.me/submissions/2852c9d1-121a-4b94-b04c-e53c77f75d60

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_92.Thm_Noba2021_Bridges_rationalPathRunningSup
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (c a : ℝ) (hc : 0 ≤ c) :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0 = 0 →
        G p = firstAbove (fun t (_ : Unit) =>
          max c (LevyExtrema.SBA.runSup p t)-p t) a () := by
  let S (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
    (⨆ r : ℚ, ENNReal.ofReal (max 0 (p (min t (Real.toNNReal (r:ℝ)))))).toReal
  let D (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := max c (S p t)-p t
  let G (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
    ⨅ r : ℚ, if 0 < Real.toNNReal (r:ℝ) ∧ a < D p (Real.toNNReal (r:ℝ))
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤
  have hS (t : ℝ≥0) : Measurable (fun p => S p t) := ENNReal.measurable_toReal.comp
    (Measurable.iSup fun r => ENNReal.measurable_ofReal.comp
      (measurable_const.max (measurable_pi_apply (min t (Real.toNNReal (r:ℝ))))))
  have hD (t : ℝ≥0) : Measurable (fun p => D p t) :=
    (measurable_const.max (hS t)).sub (measurable_pi_apply t)
  have hG : Measurable G := Measurable.iInf (fun r => Measurable.ite
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hD _)))
    measurable_const measurable_const)
  refine ⟨G,hG,?_⟩
  intro p hP h0
  let V (t : ℝ≥0) := max 0 (p t)
  have hap (t : ℝ≥0) : S p t = LevyExtrema.SBA.runSup p t := by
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
  have hRight (t : ℝ≥0) : ContinuousWithinAt (D p) (Ici t) t := by
    simp only [D,hap]
    have hS := (Noba2021.Bridges.runningSupForCadlag p hP h0).2.2 t
    exact (continuousWithinAt_const.max hS).sub (hP t).1
  have hEq : G p = firstAbove (fun t (_ : Unit) => D p t) a () := by
    apply eq_of_forall_gt_iff
    intro b
    change (⨅ r : ℚ, if 0 < Real.toNNReal (r:ℝ) ∧ a < D p (Real.toNNReal (r:ℝ))
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤) < b ↔ _
    rw [iInf_lt_iff]
    have hb := Noba2021.Bridges.rationalStrictCrossing (D p) a (b:WithTop ℝ≥0) hRight
    refine Iff.trans ?_ hb.symm
    constructor
    · rintro ⟨r,hr⟩
      split_ifs at hr with h
      · exact ⟨r,h.1,hr,h.2⟩
      · exact (not_lt_of_ge le_top hr).elim
    · rintro ⟨r,hr,hbr,ha⟩
      refine ⟨r,?_⟩
      rw [if_pos (show 0 < Real.toNNReal (r:ℝ) ∧ a < D p (Real.toNNReal (r:ℝ)) from ⟨hr,ha⟩)]
      exact hbr
  simpa only [D,hap] using hEq
