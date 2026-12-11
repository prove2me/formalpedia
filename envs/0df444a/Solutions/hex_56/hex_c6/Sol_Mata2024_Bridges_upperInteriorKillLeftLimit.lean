-- Prove2me | solution 1 for Mata2024.Bridges.upperInteriorKillLeftLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:49.125159+00:00
-- url     : https://prove2.me/submissions/9d0e168c-9967-4c07-818a-166cdc05742a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
import Theorems.hex_45.hex_73.Thm_Mata2024_Bridges_upperKillMinFormula
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) (x : ℕ→ℝ) (hx : ∀ n, x n∈Ioo 0 b) (hL : Tendsto x atTop (𝓝 b)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => (strictBelow (upper M b (x n)) 0 ω : ℝ≥0∞)) atTop
        (𝓝 (strictBelow (upper M b b) 0 ω : ℝ≥0∞)) ∧
      Tendsto (fun n => (weakBelow (upper M b (x n)) 0 ω : ℝ≥0∞)) atTop
        (𝓝 (weakBelow (upper M b b) 0 ω : ℝ≥0∞)) ∧
      (∀ n, strictBelow (upper M b (x n)) 0 ω ≤ strictBelow (upper M b b) 0 ω) ∧
      (∀ n, weakBelow (upper M b (x n)) 0 ω ≤ weakBelow (upper M b b) 0 ω) := by
  have hX := Mata2024.Bridges.rawShiftedLowerClockContinuity M hM b hb
  have hW : ∀ᵐ ω ∂P, ∀ n, weakBelow (fun t v => x n+M.X t v) 0 ω =
        strictBelow (fun t v => x n+M.X t v) 0 ω := by
    rw [ae_all_iff]
    intro n
    exact (Mata2024.Bridges.rawShiftedLowerClockContinuity M hM (x n) (hx n).1).mono (fun _ h => h.2)
  filter_upwards [hX,hW] with ω ho hw
  let Rs (z : ℝ) : ℝ≥0∞ := strictBelow (fun t v => z+M.X t v) 0 ω
  let Rw (z : ℝ) : ℝ≥0∞ := weakBelow (fun t v => z+M.X t v) 0 ω
  let S : ℝ≥0∞ := strictBelow (upper M b b) 0 ω
  let W : ℝ≥0∞ := weakBelow (upper M b b) 0 ω
  have hS (z : ℝ) (hz : z ≤ b) :
      (strictBelow (upper M b z) 0 ω : ℝ≥0∞) = min (Rs z) S :=
    (Mata2024.Bridges.upperKillMinFormula M b z hz ω).1
  have hU (z : ℝ) (hz : z ≤ b) :
      (weakBelow (upper M b z) 0 ω : ℝ≥0∞) = min (Rw z) W :=
    (Mata2024.Bridges.upperKillMinFormula M b z hz ω).2
  have hRs : Tendsto (fun n => Rs (x n)) atTop (𝓝 (Rs b)) := ho.1.tendsto.comp hL
  have hRw : Tendsto (fun n => Rw (x n)) atTop (𝓝 (Rw b)) := by
    have he : Rw b = Rs b := ho.2
    exact (he.symm ▸ hRs).congr (fun n => (hw n).symm)
  refine ⟨?_,?_,?_,?_⟩
  · have K : Tendsto (fun n => min (Rs (x n)) S) atTop (𝓝 (min (Rs b) S)) :=
      hRs.min tendsto_const_nhds
    rw [← hS b le_rfl] at K
    exact K.congr (fun n => (hS (x n) (hx n).2.le).symm)
  · have K : Tendsto (fun n => min (Rw (x n)) W) atTop (𝓝 (min (Rw b) W)) :=
      hRw.min tendsto_const_nhds
    rw [← hU b le_rfl] at K
    exact K.congr (fun n => (hU (x n) (hx n).2.le).symm)
  · intro n
    have E := hS (x n) (hx n).2.le
    exact E ▸ min_le_right _ _
  · intro n
    have E := hU (x n) (hx n).2.le
    exact E ▸ min_le_right _ _
