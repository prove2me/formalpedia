-- Prove2me | solution 1 for GlobalTheory.T.star_depth_twisted_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:01.615579+00:00
-- url     : https://prove2.me/submissions/3487dac0-df9d-4011-8ecb-a8f3af3744ee

import Mathlib
import Definitions.hex_9a.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGalois
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariant
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_31.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGaloisStatement
import Theorems.hex_59.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarDepthTwist_isTwG_starDepth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (ψ w : InvFun O), IsTwG w0 ψ → IsTwG w0 w → IsTwG w0 (starDepth bar ψ w) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist.isTwG_starDepth | exact GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist.isTwG_starDepth | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist.isTwG_starDepth <;> assumption)
end _root_.GlobalTheory.T
