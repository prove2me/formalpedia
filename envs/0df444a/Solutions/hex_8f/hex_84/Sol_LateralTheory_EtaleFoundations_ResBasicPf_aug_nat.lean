-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResBasicPf.aug_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:56:20.77414+00:00
-- url     : https://prove2.me/submissions/08937e97-0371-4bbf-9422-9ea6314978f4

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
import Theorems.hex_34.hex_36.Thm_LateralTheory_EtaleFoundations_ResBasicPf_resMap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.ResBasicPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) :
    resAug F ≫ resMap R φ = (CochainComplex.singleFunctor (Shv R) 0).map φ ≫ resAug G := by
  rw [resMap_eq]; exact InjectiveResolution.Hom.ι'_comp_hom' _
end LateralTheory.EtaleFoundations.ResBasicPf
