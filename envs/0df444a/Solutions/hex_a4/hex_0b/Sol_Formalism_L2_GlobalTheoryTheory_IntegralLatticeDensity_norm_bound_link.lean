-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.norm_bound_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:16:58.450479+00:00
-- url     : https://prove2.me/submissions/b1459c03-cb7d-4ba1-b20d-7c27f7a017af

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_82.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_ed.hex_82.Thm_Formalism_L2_Ker_Base_eNat_normSq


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkNormB :=
  fun D cc hcc δ hδ B χ hχ _ _ _ _ hA =>
    B.eNat_normSq hcc hδ (base_linkage_nonempty D cc δ B) (SO.stdOK B hcc hδ) χ hχ hA
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
