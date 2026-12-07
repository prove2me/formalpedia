-- Prove2me | solution 2 for GroundTheory.LocalField.natCast_toNat_min
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:09.027965+00:00
-- url     : https://prove2.me/submissions/8c7b3b96-3e10-447e-bafb-3ff5ecc80f98

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
theorem solution (n : ℕ∞) (m : ℕ) : (((min n m).toNat : ℕ) : ℕ∞) = min n m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
