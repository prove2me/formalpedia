-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:50:49.934227+00:00
-- url     : https://prove2.me/submissions/92731c15-5d22-443d-baff-ac10c561fa9b

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution {As AA OC : Type} [CommRing As] [CommRing AA] [CommRing OC] (jA : As →+* AA)
    (ϑ : AA →+* OC) {r : ℕ} (M : Matrix (Fin r) (Fin r) As) (i j : Fin r) :
    ((M.map jA).map ϑ - 1) i j = (ϑ.comp jA) ((M - 1) i j) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
