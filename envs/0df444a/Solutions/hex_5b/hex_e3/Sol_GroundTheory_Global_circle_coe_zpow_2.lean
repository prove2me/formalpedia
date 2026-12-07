-- Prove2me | solution 2 for GroundTheory.Global.circle_coe_zpow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:31.969747+00:00
-- url     : https://prove2.me/submissions/a9c21cb1-aa75-4f80-b382-4d5d74a9c4ca

import Mathlib
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_d1.hex_5a.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnits
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex
theorem solution (z : Circle) (m : ℤ) : ((z ^ m : Circle) : ℂ) = (z : ℂ) ^ m := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
