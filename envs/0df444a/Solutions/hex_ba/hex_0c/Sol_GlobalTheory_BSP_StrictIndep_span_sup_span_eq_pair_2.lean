-- Prove2me | solution 2 for GlobalTheory.BSP.StrictIndep.span_sup_span_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:01.668491+00:00
-- url     : https://prove2.me/submissions/0d79c81c-1e56-4880-a4a4-2577eea5da87

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StrictIndep
variable {S A : Type} [CommRing S] [CommRing A]
namespace GlobalTheory.BSP.StrictIndep
theorem _root_.solution (x y : S) :
    Ideal.span {x} ⊔ Ideal.span {y} = Ideal.span ({x, y} : Set S) := by
  rw [← Ideal.span_union, Set.singleton_union]
end GlobalTheory.BSP.StrictIndep
