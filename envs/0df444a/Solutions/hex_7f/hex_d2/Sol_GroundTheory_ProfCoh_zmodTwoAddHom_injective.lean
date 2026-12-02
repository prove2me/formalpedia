-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodTwoAddHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:53.495733+00:00
-- url     : https://prove2.me/submissions/fac18f64-2c85-4a9b-bdff-d650393c0c4a

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
import Theorems.hex_02.hex_34.Thm_GroundTheory_ProfCoh_zmodTwoAddHom_one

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
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {W : Type u} [Group W]
namespace GroundTheory.ProfCoh
theorem _root_.solution {N : Type*} [AddCommGroup N] {m : N} (hm : 2 • m = 0)
    (hm0 : m ≠ 0) : Function.Injective (zmodTwoAddHom m hm) :=
  (injective_iff_map_eq_zero _).2 fun a ha => by
    fin_cases a
    · rfl
    · exact absurd ((zmodTwoAddHom_one m hm).symm.trans ha) hm0
end GroundTheory.ProfCoh
