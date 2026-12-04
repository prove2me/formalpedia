-- Prove2me | solution 1 for GroundTheory.ProfCoh.galCupClass_eq_zero_iff_of_isSepClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:47.705193+00:00
-- url     : https://prove2.me/submissions/93502da2-6c42-4522-bc56-392aca5a32e7

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Theorems.hex_7a.hex_57.Thm_GroundTheory_ProfCoh_galCupClass_eq_zero_iff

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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {Ksep : Type} [Field Ksep] [Algebra K Ksep]
    [IsSepClosure K Ksep] (χ : Additive Gal(Ksep/K) →ₜ+ QZ) (a : Kˣ) :
    galCupClass K Ksep χ a = 0 ↔
      ∃ y : fixedField (charKer (charAdd χ)), Algebra.norm K y = (a : K) :=
  galCupClass_eq_zero_iff χ a
end GroundTheory.ProfCoh
