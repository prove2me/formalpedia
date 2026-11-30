-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.logdE_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:06.064476+00:00
-- url     : https://prove2.me/submissions/c26ca213-97ab-422f-90d6-97cfac10cd60

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
theorem _root_.solution (D : D7) : 0 ≤ logdE D := by
  unfold logdE
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr D.host.E| := Int.one_le_abs (discr_ne_zero D.host.E)
  exact_mod_cast h
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
