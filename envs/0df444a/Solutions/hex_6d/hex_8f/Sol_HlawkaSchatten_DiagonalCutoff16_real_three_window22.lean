-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff16.real_three_window22
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-26T01:14:19.230328+00:00
-- url     : https://prove2.me/submissions/d7c47d01-b9ea-4b58-a343-c5e0d2c3a96b

import Theorems.hex_bf.hex_19.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s000_001
import Theorems.hex_34.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s002_003
import Theorems.hex_59.hex_78.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s004_005
import Theorems.hex_27.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s006_007
import Theorems.hex_50.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s008_009
import Theorems.hex_d2.hex_32.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s010_011
import Theorems.hex_9f.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s012_013
import Theorems.hex_02.hex_57.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w022_s014_015
import Mathlib.Tactic.Linarith
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem solution :
    ∀ p : ℝ, (19 : ℝ) ≤ p → p ≤ (39/2 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by

  intro p hpa hpb
  by_cases h0 : p ≤ (305/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s000_001 p (by linarith) h0
  by_cases h1 : p ≤ (153/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s002_003 p (by linarith) h1
  by_cases h2 : p ≤ (307/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s004_005 p (by linarith) h2
  by_cases h3 : p ≤ (77/4 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s006_007 p (by linarith) h3
  by_cases h4 : p ≤ (309/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s008_009 p (by linarith) h4
  by_cases h5 : p ≤ (155/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s010_011 p (by linarith) h5
  by_cases h6 : p ≤ (311/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s012_013 p (by linarith) h6
  exact HlawkaSchatten.DiagonalCutoff16.real_three_w022_s014_015 p (by linarith) hpb
#print axioms solution
