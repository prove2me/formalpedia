-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.fl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:46:21.902327+00:00
-- url     : https://prove2.me/submissions/24cc1111-e2de-49ef-bd70-83e2ed1181d1

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
import Theorems.hex_51.hex_ad.Thm_PositivityTheory_UnitarySelfGeneration_GF_Up_inv
import Theorems.hex_52.hex_dd.Thm_PositivityTheory_UnitarySelfGeneration_GF_fl_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {r : ℕ}
variable {F F' : Type} [Field F] [Field F']
namespace PositivityTheory.UnitarySelfGeneration.GF
theorem _root_.solution (M C : Matrix (Fin r) (Fin r) F) (hC : Up C) (h0 : C.det ≠ 0) (i : ℕ) : fl (M * C) i = fl M i := by
  refine le_antisymm (fl_mul_le M C hC i) ?_
  have := fl_mul_le (M * C) C⁻¹ (hC.inv h0) i
  rwa [Matrix.mul_assoc, mul_nonsing_inv _ (IsUnit.mk0 _ h0), Matrix.mul_one] at this
end PositivityTheory.UnitarySelfGeneration.GF
