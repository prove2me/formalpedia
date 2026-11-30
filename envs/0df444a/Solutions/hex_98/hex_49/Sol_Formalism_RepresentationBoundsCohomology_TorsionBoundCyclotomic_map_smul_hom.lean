-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.map_smul_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:24:36.363053+00:00
-- url     : https://prove2.me/submissions/dfb96a41-3cba-4ec8-aca7-e72b162a7aa6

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
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) : (c • M).map f = f c • M.map f := by
  ext i j; simp
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
