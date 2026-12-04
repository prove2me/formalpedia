-- Prove2me | solution 1 for GroundTheory.ProfCoh.galFixedFieldEquivOpen_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:51.646019+00:00
-- url     : https://prove2.me/submissions/3be25456-68e6-438a-997a-da0da0f1e51e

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
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenSubgroup Gal(Ω/K)) (σ : (U : Subgroup Gal(Ω/K)))
    (x : Ω) : ((galFixedFieldEquivOpen U).symm σ) x = (σ : Gal(Ω/K)) x := by
  conv_rhs => rw [← (galFixedFieldEquivOpen U).apply_symm_apply σ]
  rfl
end GroundTheory.ProfCoh
