-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:10:09.737101+00:00
-- url     : https://prove2.me/submissions/1e43f236-ac84-43b7-898d-9b096af795fa

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Theorems.hex_d5.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_linkage_at_split_prime
import Theorems.hex_71.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_at_prime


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkBaseEx := fun D => base_linkage_at_prime D (isometry_linkage_at_split_prime D)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
