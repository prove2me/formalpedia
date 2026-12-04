-- Prove2me | solution 1 for GroundTheory.ProfCoh.gsRootsOfUnityIso_hom_rootsOfUnityToSUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:28:04.37128+00:00
-- url     : https://prove2.me/submissions/4227e896-384c-462c-9ced-283b553b71f8

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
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
open NumberField IsDedekindDomain CategoryTheory
universe u
noncomputable section
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) [NeZero n] :
    (gsRootsOfUnityIso S hL n).hom ≫ (Rep.resFunctor _).map
        (rootsOfUnityToSUnits (placesOver S) (maxUnramifiedOutside L Ω (placesOver S)) n) =
      (Rep.resFunctor _).map (rootsOfUnityToSUnits S (maxUnramifiedOutside F Ω S) n) ≫
        (gsSUnitsIso S hL).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro _
  rfl
end GroundTheory.ProfCoh
