-- Prove2me | solution 1 for GroundTheory.ProfCoh.valuation_le_one_of_isIntegral_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:29.881043+00:00
-- url     : https://prove2.me/submissions/1d3f557f-3659-467e-bbb1-5bc3d5904e49

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_6b.hex_d6.Thm_GroundTheory_ProfCoh_valuation_algebraMap_integer_le_one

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
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution {x : L} (hx : IsIntegral (S.integer F) x)
    {w : HeightOneSpectrum (𝓞 L)} (hw : w ∉ placesOver S) : w.valuation L x ≤ 1 :=
  valuation_le_one_of_isIntegral (w.valuation L)
    (fun r => valuation_algebraMap_integer_le_one S hw r) hx
end GroundTheory.ProfCoh
