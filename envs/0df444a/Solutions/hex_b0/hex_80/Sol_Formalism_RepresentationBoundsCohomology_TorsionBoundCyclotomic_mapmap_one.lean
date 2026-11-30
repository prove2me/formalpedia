-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:58:01.851072+00:00
-- url     : https://prove2.me/submissions/0cc57b4d-7603-457d-b9a4-3ec44c92e20f

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight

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
theorem _root_.solution {As AA WC : Type} [CommRing As] [CommRing AA] [CommRing WC] (jA : As →+* AA)
    (ι : AA →+* WC) {r : ℕ} : (((1 : Matrix (Fin r) (Fin r) As)).map jA).map ι = 1 := by
  rw [Matrix.map_one jA (map_zero jA) (map_one jA), Matrix.map_one ι (map_zero ι) (map_one ι)]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
