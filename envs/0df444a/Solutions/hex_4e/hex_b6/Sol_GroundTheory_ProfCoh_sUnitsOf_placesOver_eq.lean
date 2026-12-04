-- Prove2me | solution 1 for GroundTheory.ProfCoh.sUnitsOf_placesOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:22:01.050638+00:00
-- url     : https://prove2.me/submissions/8ca5e0b5-0286-45a9-8b24-d7832e8b5834

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_f4.hex_d0.Thm_GroundTheory_ProfCoh_isIntegral_integer_iff_placesOver
import Theorems.hex_3f.hex_bc.Thm_GroundTheory_ProfCoh_mem_sUnitsOf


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    sUnitsOf (placesOver S : Set (HeightOneSpectrum (𝓞 L))) E = sUnitsOf S E := by
  ext x
  rw [mem_sUnitsOf, mem_sUnitsOf, isIntegral_integer_iff_placesOver (L := L) S,
    isIntegral_integer_iff_placesOver (L := L) S]
end GroundTheory.ProfCoh
