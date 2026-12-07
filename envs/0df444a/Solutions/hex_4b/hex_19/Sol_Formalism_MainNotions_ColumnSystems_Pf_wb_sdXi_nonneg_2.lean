-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:15:21.495979+00:00
-- url     : https://prove2.me/submissions/e8592ece-0596-463d-9254-e2834a93945b

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
theorem solution (r a : ℕ) : (0 : ℚ) ≤ (sdXi r a : ℚ) := by 
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
