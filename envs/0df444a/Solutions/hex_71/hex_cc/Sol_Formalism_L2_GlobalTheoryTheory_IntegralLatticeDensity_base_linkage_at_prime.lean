-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_at_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:50.243733+00:00
-- url     : https://prove2.me/submissions/908dc953-fee2-4458-b91e-16f7b214860a

import Mathlib
import Definitions.hex_ac.hex_f8.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFourSq
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Theorems.hex_e0.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_linkage_trivial_level
import Theorems.hex_b6.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_exists_link
import Theorems.hex_00.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_extension_link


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
theorem _root_.solution : LinkBaseP :=
  fun D hp => base_exists_link D (isometry_extension_link D (isometry_linkage_trivial_level D)) hp
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
