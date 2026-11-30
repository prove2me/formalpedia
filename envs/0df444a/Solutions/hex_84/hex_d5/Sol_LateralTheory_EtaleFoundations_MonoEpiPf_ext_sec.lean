-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.MonoEpiPf.ext_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:54.4467+00:00
-- url     : https://prove2.me/submissions/1cda9727-ad66-4064-aae5-d4af79cca96f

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
theorem _root_.solution {F G : Shv R} (φ ψ : F ⟶ G)
    (h : ∀ U (a : Sec F U), Sec.map φ a = Sec.map ψ a) : φ = ψ := by
  apply Sheaf.hom_ext
  ext U a
  induction U using Opposite.rec with | op U => ?_
  exact h U a
end LateralTheory.EtaleFoundations.MonoEpiPf
