-- Prove2me | solution 1 for ThreeSum.LocalParameterBounds.prime_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:13:47.121124+00:00
-- url     : https://prove2.me/submissions/b8af746d-a95a-464f-bcd2-44da5d9f5293

import Definitions.hex_7c.hex_da.Def_Submission_ThreeSum_LightLocalParameters
import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
import Definitions.hex_2c.hex_74.Def_Submission_ThreeSum_LocalParameterBounds
import Theorems.hex_02.hex_ed.Thm_ThreeSum_LocalParameterBounds_root_bound
import Theorems.hex_f3.hex_1b.Thm_ThreeSum_LocalCoverBounds_selectedPrime_spec


set_option autoImplicit false
open ThreeSum ThreeSum.LocalParameterBounds
open LocalCoverBounds
set_option maxHeartbeats 1000000
namespace ThreeSum.LocalParameterBounds
theorem _root_.solution (h : ℕ) : localPrime h ≤ 2^(514*h+2) := by
  have hp := (selectedPrime_spec (localThreshold h)).2.2
  have hr := root_bound h
  change localPrime h ≤ _ at hp
  rw [pow_add]
  norm_num
  omega
end ThreeSum.LocalParameterBounds
