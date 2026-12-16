-- Prove2me | solution 1 for RoulletRioul2026.mgl_fails_of_refutation
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:29:25.582708+00:00
-- url     : https://prove2.me/submissions/c331ad9b-c569-4b30-989a-e7ebc2d2c20b

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem mgl_fails_of_refutation_arch
    (H : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y)) :
    ¬ MGLHolds (ZMod 3) := by
  obtain ⟨η, hη, hH⟩ := H
  intro hM
  unfold MGLHolds at hM
  rw [ZMod.card, Nat.cast_ofNat] at hM
  have hl : 0 < log 3 := log_pos (by norm_num)
  set d := min η (log 3) / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdη : d < η := by have := min_le_left η (log 3); linarith
  have hdl : d < log 3 := by have := min_le_right η (log 3); linarith
  have hy : log 3 - d ∈ Ioo (log 3 - η) (log 3) := ⟨by linarith, by linarith⟩
  have hx2 : log 3 - d / 2 ∈ Ioo (log 3 - η) (log 3) := ⟨by linarith, by linarith⟩
  have hcv := (hM (log 3 - d) ⟨by linarith, by linarith⟩).2
    (⟨by linarith, by linarith⟩ : log 3 - d ∈ Icc 0 (log 3))
    (⟨by linarith, by linarith⟩ : log 3 - d / 2 ∈ Icc 0 (log 3))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcc := (hH (log 3 - d) hy).2 hy hx2 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact absurd hcv (not_le.2 hcc)



end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution
    (H : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y)) :
    ¬ MGLHolds (ZMod 3) := by
  apply RoulletRioul2026.mgl_fails_of_refutation_arch <;> assumption
