-- Prove2me | solution 1 for GroundTheory.ProfCoh.valuation_algebraMap_integer_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:59.85376+00:00
-- url     : https://prove2.me/submissions/ffb80698-0937-4fb8-83ee-017163f0dbd6

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_cf.hex_dd.Thm_GroundTheory_ProfCoh_mem_placesOver_iff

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
theorem _root_.solution {w : HeightOneSpectrum (𝓞 L)} (hw : w ∉ placesOver S)
    (r : S.integer F) : w.valuation L (algebraMap F L r) ≤ 1 := by
  have hv : underPlace (F := F) w ∉ S := fun h => hw (mem_placesOver_iff.2 h)
  rw [← valuation_liesOver (K := F) L (underPlace (F := F) w) w]
  exact pow_le_one₀ zero_le (r.2 _ hv)
end GroundTheory.ProfCoh
