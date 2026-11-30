-- Prove2me | solution 1 for HlawkaSchatten.DiagonalBelow16.cutoff255over16
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T00:54:56.9679+00:00
-- url     : https://prove2.me/submissions/8dbc1de5-227d-461a-a3b3-dc8a59266dc7

import Theorems.hex_bb.hex_de.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w000_s000_001
import Theorems.hex_66.hex_69.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w000_s002_003
import Theorems.hex_40.hex_38.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w000_s004_005
import Theorems.hex_ee.hex_6d.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w000_s006_007
import Theorems.hex_0a.hex_43.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s000_001
import Theorems.hex_1c.hex_fd.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s002_003
import Theorems.hex_38.hex_b3.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s004_005
import Theorems.hex_f9.hex_7c.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s006_007
import Theorems.hex_46.hex_43.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s000_001
import Theorems.hex_89.hex_c2.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s002_003
import Theorems.hex_ff.hex_f0.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s004_005
import Theorems.hex_fd.hex_25.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s006_007
import Theorems.hex_af.hex_56.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w003_s000_001
import Theorems.hex_47.hex_64.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w003_s002_003
import Theorems.hex_13.hex_08.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w003_s004_005
import Theorems.hex_57.hex_81.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w003_s006_007
import Theorems.hex_35.hex_f1.Thm_HlawkaSchatten_DiagonalCutoff_cutoff16
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (255/16 : ℝ) ≤ p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p) := by
  intro p hp
  by_cases h16 : 16 ≤ p
  · exact HlawkaSchatten.DiagonalCutoff.cutoff16 p h16
  apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p (by linarith)
  by_cases hb0 : p ≤ (4081/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w000_s000_001 p (by linarith) hb0
  by_cases hb1 : p ≤ (2041/128 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w000_s002_003 p (by linarith) hb1
  by_cases hb2 : p ≤ (4083/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w000_s004_005 p (by linarith) hb2
  by_cases hb3 : p ≤ (1021/64 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w000_s006_007 p (by linarith) hb3
  by_cases hb4 : p ≤ (4085/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s000_001 p (by linarith) hb4
  by_cases hb5 : p ≤ (2043/128 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s002_003 p (by linarith) hb5
  by_cases hb6 : p ≤ (4087/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s004_005 p (by linarith) hb6
  by_cases hb7 : p ≤ (511/32 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s006_007 p (by linarith) hb7
  by_cases hb8 : p ≤ (4089/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s000_001 p (by linarith) hb8
  by_cases hb9 : p ≤ (2045/128 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s002_003 p (by linarith) hb9
  by_cases hb10 : p ≤ (4091/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s004_005 p (by linarith) hb10
  by_cases hb11 : p ≤ (1023/64 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w002_s006_007 p (by linarith) hb11
  by_cases hb12 : p ≤ (4093/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w003_s000_001 p (by linarith) hb12
  by_cases hb13 : p ≤ (2047/128 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w003_s002_003 p (by linarith) hb13
  by_cases hb14 : p ≤ (4095/256 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w003_s004_005 p (by linarith) hb14
  exact HlawkaSchatten.DiagonalBelow16.real_three_w003_s006_007 p (by linarith) (by linarith)

#print axioms solution
