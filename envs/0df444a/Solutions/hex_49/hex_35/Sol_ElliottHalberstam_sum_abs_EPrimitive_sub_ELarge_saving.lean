-- Prove2me | solution 1 for ElliottHalberstam.sum_abs_EPrimitive_sub_ELarge_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:28:00.227682+00:00
-- url     : https://prove2.me/submissions/f32d18ae-f07d-47d6-ad32-4dbd17f3fd21

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_14.hex_68.Thm_ElliottHalberstam_abs_EPrimitive_sub_ELarge_le
import Theorems.hex_89.hex_32.Thm_ElliottHalberstam_smallConductorMass_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, |EPrimitive x q - ELarge x D q| ≤ K * x / Real.log x ^ A := by
  obtain ⟨K, hK, hb⟩ := smallConductorMass_saving hA hB
  refine ⟨K, hK, fun x hx D Q hD hQ ↦ ?_⟩
  refine le_trans (sum_le_sum ?_) (hb x hx D Q hD hQ)
  intro q hq
  have h := (mem_Icc.mp hq).1
  have : NeZero q := ⟨by omega⟩
  exact abs_EPrimitive_sub_ELarge_le x D
