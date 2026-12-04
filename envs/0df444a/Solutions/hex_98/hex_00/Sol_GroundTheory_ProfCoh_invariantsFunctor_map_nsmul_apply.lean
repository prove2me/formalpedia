-- Prove2me | solution 1 for GroundTheory.ProfCoh.invariantsFunctor_map_nsmul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:19:40.805653+00:00
-- url     : https://prove2.me/submissions/feb496a5-0c03-4fcb-a684-daeb0f338bfa

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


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
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
  (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal)
omit [IsGalois F Ω] [IsSepClosed Ω] [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (w : (galSUnits S (maxUnramifiedOutside F Ω S)).ρ.invariants) :
    ((Rep.invariantsFunctor (ULift.{u} ℤ) (galUnramifiedOutside F Ω S)).map
      (n • 𝟙 (galSUnits S (maxUnramifiedOutside F Ω S)))).hom w = n • w := by
  apply Subtype.ext
  change (n • 𝟙 (galSUnits S (maxUnramifiedOutside F Ω S))).hom w.1 = _
  rw [nsmul_id_hom_apply]
  rfl
end GroundTheory.ProfCoh
