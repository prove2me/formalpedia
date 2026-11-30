-- Prove2me | solution 1 for Sendov.B38_39.A_hi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:34:43.73723+00:00
-- url     : https://prove2.me/submissions/316f9b99-3859-49d1-9c6d-bb7291a2ac86

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_31.hex_71.Def_Sendov_FiniteRange_Degree38_39

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B38_39
namespace Sendov.B38_39
theorem _root_.solution (α : ℝ) : A 39 α = 1 - 2 * α / 38 := by rw [A, M]; push_cast; ring
end Sendov.B38_39
