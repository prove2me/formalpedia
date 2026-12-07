-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.symDim_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:43.591498+00:00
-- url     : https://prove2.me/submissions/e766e714-1af2-421a-88ac-d27914a5ec79

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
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
open Formalism.MainNotions.G Finset
theorem solution (m g : ℕ) : symDim (m + 1) (g : ℤ) = sd m g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
