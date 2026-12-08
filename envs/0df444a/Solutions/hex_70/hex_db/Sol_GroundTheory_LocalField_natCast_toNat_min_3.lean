-- Prove2me | solution 3 for GroundTheory.LocalField.natCast_toNat_min
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:07.046122+00:00
-- url     : https://prove2.me/submissions/3f85ee3a-938b-4d93-94ac-6f73bbdd9407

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold min; first | rfl | omega | ring | norm_num | simp_all | grind)
