-- Prove2me | solution 1 for GroundTheory.ProfCoh.h2IntAddEquiv_charClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:21.012883+00:00
-- url     : https://prove2.me/submissions/5bf4541e-0cc2-47b7-8d9b-d21a44f28e0d

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {G : Type} [Group G] [Fintype G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (χ : Additive G →+ AddCircle (1 : ℚ)) :
    GroundTheory.GroupCoh.h2IntAddEquiv G (charClass χ) = χ :=
  (GroundTheory.GroupCoh.h2IntAddEquiv G).apply_symm_apply χ
end GroundTheory.ProfCoh
