-- Prove2me | solution 1 for GroundTheory.ProfCoh.map_inclusion_mem_sUnitsMax_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:03:23.478922+00:00
-- url     : https://prove2.me/submissions/934e3159-1733-4fb0-883e-27e8e9ace725

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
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
variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution {L : IntermediateField F Ω}
    (hL : L ≤ maxUnramifiedOutside F Ω S) {x : Lˣ} :
    Units.map (IntermediateField.inclusion hL : L →* maxUnramifiedOutside F Ω S) x ∈
      sUnitsMax F Ω S ↔ x ∈ sUnitsOf S L := by
  let f := (IntermediateField.inclusion hL).restrictScalars (S.integer F)
  have hf : Function.Injective f := (IntermediateField.inclusion hL).toRingHom.injective
  constructor
  · intro h
    refine ⟨(isIntegral_algHom_iff f hf).1 h.1, (isIntegral_algHom_iff f hf).1 ?_⟩
    have := h.2
    rwa [← map_inv] at this
  · intro h
    refine ⟨(isIntegral_algHom_iff f hf).2 h.1, ?_⟩
    rw [← map_inv]
    exact (isIntegral_algHom_iff f hf).2 h.2
end GroundTheory.ProfCoh
