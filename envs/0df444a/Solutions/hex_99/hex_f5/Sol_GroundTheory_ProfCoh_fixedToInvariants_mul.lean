-- Prove2me | solution 1 for GroundTheory.ProfCoh.fixedToInvariants_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:44.238759+00:00
-- url     : https://prove2.me/submissions/59020fc6-eb56-4ddf-bfae-3a3b8da74da4

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [IsSepClosure K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (H : Subgroup Gal(Ω/K)) (u v : Abstract.fixedModule Ωˣ H) :
    fixedToInvariants H (u * v) = fixedToInvariants H u + fixedToInvariants H v :=
  rfl
end GroundTheory.ProfCoh
