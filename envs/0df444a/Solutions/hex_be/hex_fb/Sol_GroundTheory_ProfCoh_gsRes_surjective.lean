-- Prove2me | solution 1 for GroundTheory.ProfCoh.gsRes_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:44:12.096877+00:00
-- url     : https://prove2.me/submissions/c399584f-b2ad-4fc8-8676-1c0575acc92c

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_90.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict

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
open NumberField IsDedekindDomain
noncomputable section
universe u
variable {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {S T U : Set (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : T ⊆ S) : Function.Surjective (gsRes (Ω := Ω) h) := fun τ =>
  ⟨AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S) (gsAutExtend T τ), by
    rw [gsRes_restrictNormalHom]
    exact (AlgEquiv.restrictNormalHom_surjective (K₁ := maxUnramifiedOutside K Ω T) Ω τ).choose_spec⟩
end GroundTheory.ProfCoh
