-- Prove2me | solution 1 for ElliottHalberstam.trimmedError_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:32:26.552639+00:00
-- url     : https://prove2.me/submissions/b07bb851-f4de-421b-af5f-9c7789d1741b

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare
import Theorems.hex_1d.hex_e6.Thm_ElliottHalberstam_residueRMS_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {θ A B : ℝ} (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, trimmedError x B q ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, hC, hc⟩ := residueRMS_saving hθ (show 0 < A + B by linarith)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, Real.log x ^ B * residueRMS x q := by
      refine sum_le_sum fun q hq ↦ ?_
      have := (mem_Icc.mp hq).1
      have : NeZero q := ⟨by omega⟩
      rw [trimmedError, dif_neg (NeZero.ne q)]
      refine ciSup_le fun a ↦ ?_
      split
      · rw [residueRMS, dif_neg (NeZero.ne q)]
        positivity
      · rename_i ha
        exact le_of_not_gt fun h ↦ ha (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ ≤ Real.log x ^ B * (C * x / Real.log x ^ (A + B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hc x hx) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hL]
      field_simp
