-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.tl_symDim_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:44.083376+00:00
-- url     : https://prove2.me/submissions/881da47b-3e56-41e8-9fe4-3991ec2b66c7

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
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
open Formalism.MainNotions.G Function
theorem solution (m g : ℕ) : symDim (m + 1) (g : ℤ) = sd m g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
