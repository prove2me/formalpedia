-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.isTrivialOn_stdChar_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:06:31.754111+00:00
-- url     : https://prove2.me/submissions/a359058f-1670-4627-b671-0860e8be8d35

import Mathlib
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Theorems.hex_c4.hex_da.Thm_GroundTheory_LocalField_Padic_stdChar_eq_one_of_norm_le_one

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
open ValuativeRel MeasureTheory
open scoped NNReal ENNReal
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution : IsTrivialOn (stdChar p) 0 := fun x hx =>
  stdChar_eq_one_of_norm_le_one p ((mem_integer_iff_norm_le_one p x).mp (mem_valBall_zero_iff.mp hx))
end GroundTheory.LocalField.Padic
