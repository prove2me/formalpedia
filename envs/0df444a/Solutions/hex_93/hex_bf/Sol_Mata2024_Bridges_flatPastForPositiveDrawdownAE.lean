-- Prove2me | solution 1 for Mata2024.Bridges.flatPastForPositiveDrawdownAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:51:09.868931+00:00
-- url     : https://prove2.me/submissions/67f40d8c-8055-4584-8309-7036435e5f43

import Theorems.hex_e2.hex_03.Thm_Mata2024_Bridges_rightFlatExceptionalPointsCountable
import Theorems.hex_72.hex_02.Thm_Mata2024_Bridges_runningSupRightFlatAtPositiveDrawdown
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h₀ : X 0=0) :
    let S (t : ℝ) := LevyExtrema.SBA.runSup X t.toNNReal
    ∀ᵐ t : ℝ ∂volume.restrict (Ici (0:ℝ)), X t.toNNReal < S t → 0 < t →
      ∃ q : ℚ, max (q:ℝ) 0 < t ∧ S (max (q:ℝ) 0) = S t := by
  dsimp only
  let S (t : ℝ) := LevyExtrema.SBA.runSup X t.toNNReal
  let A : Set ℝ := {t | 0 < t ∧ X t.toNNReal < S t}
  have hMon : Monotone S := (Noba2021.Bridges.runningSupForCadlag X hX h₀).1.comp Real.toNNReal_monotone
  have hFlat (t : ℝ) (ht : t ∈ A) : ∃ u>t,S u = S t := by
    obtain ⟨u,hu,he⟩ := Mata2024.Bridges.runningSupRightFlatAtPositiveDrawdown X hX h₀ t.toNNReal ht.2
    exact ⟨u,by rw [← Real.coe_toNNReal _ ht.1.le]; exact_mod_cast hu,by simpa only [S,Real.toNNReal_coe] using he⟩
  have hCount := Mata2024.Bridges.rightFlatExceptionalPointsCountable S hMon A hFlat
  have H := ae_restrict_of_ae (s:=Ici (0:ℝ)) (hCount.ae_notMem volume)
  filter_upwards [H] with t ht htD ht0
  have hE : ∃ q : ℚ,(q:ℝ)<t ∧ S q = S t := by
    by_contra hn
    exact ht ⟨⟨ht0,htD⟩,hn⟩
  obtain ⟨q,hq,he⟩ := hE
  refine ⟨q,max_lt hq ht0,?_⟩
  change S (max (q:ℝ) 0) = S t
  apply le_antisymm (hMon (max_lt hq ht0).le)
  rw [← he]
  exact hMon (le_max_left (q:ℝ) 0)
