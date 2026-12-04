-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.delta_nonzero_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:36:05.518953+00:00
-- url     : https://prove2.me/submissions/1549ebf6-2be0-4290-8adc-9323b00d8653

import Mathlib
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Theorems.hex_a7.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_discrNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkDeltaNe := by
  intro D cc hcc δ hδ e
  apply discrNe D cc hcc.1
  rw [← (show δ ^ 12 = discr (lamOf D cc 1) from hδ), e]
  norm_num
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
