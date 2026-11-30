-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.MonoEpiPf.epi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:51.317612+00:00
-- url     : https://prove2.me/submissions/782700e6-a0c1-4efe-88d0-5f5dbcfe6bb3

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MonoEpiPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.MonoEpiPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) :
    Epi φ ↔ ∀ U (b : Sec G U), Loc U fun V g => ∃ a : Sec F V, Sec.map φ a = Sec.res g b := by
  rw [← Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{1} (ULift.{1} R))]
  constructor
  · intro h U b
    refine ⟨Presheaf.imageSieve φ.hom b, h.imageSieve_mem b, fun V g hg => ?_⟩
    rw [Presheaf.imageSieve_apply] at hg
    exact hg
  · intro h
    refine ⟨fun {U} b => ?_⟩
    obtain ⟨S, hS, hP⟩ := h U b
    refine Scheme.etaleTopology.superset_covering (fun V g hg => ?_) hS
    rw [Presheaf.imageSieve_apply]
    exact hP V g hg
end LateralTheory.EtaleFoundations.MonoEpiPf
