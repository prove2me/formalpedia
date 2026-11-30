-- Prove2me | solution 1 for HlawkaSchatten.DiagonalBelow16.real_three_w002_s000_001
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T00:46:29.581124+00:00
-- url     : https://prove2.me/submissions/3d24d4d3-d244-490d-823a-c2397cc8b064

import Theorems.hex_54.hex_d9.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s000_000
import Theorems.hex_7c.hex_ae.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s001_001
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (511/32 : ℝ) ≤ p → p ≤ (4089/256 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hq
  by_cases h : p ≤ (8177/512 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s000_000 p (by linarith) h
  exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s001_001 p (by linarith) hq

#print axioms solution
