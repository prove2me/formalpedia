-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:17.381805+00:00
-- url     : https://prove2.me/submissions/0e462e10-ec65-40d9-98a6-b07af1de1a44

import Mathlib
import Definitions.hex_3b.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a : Fin (n - 1)) :
    f (leadMinor M a) = leadMinor (f.mapMatrix M) a := by
  unfold leadMinor pivotMinor
  rw [RingHom.map_det]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree
