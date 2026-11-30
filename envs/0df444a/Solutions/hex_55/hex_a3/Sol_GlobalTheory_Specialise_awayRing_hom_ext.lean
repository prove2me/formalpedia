-- Prove2me | solution 1 for GlobalTheory.Specialise.awayRing_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:28:12.03549+00:00
-- url     : https://prove2.me/submissions/b5472c82-1ab2-4bdc-adaf-53a48664d298

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K}
namespace GlobalTheory.Specialise
theorem _root_.solution (hi : Function.Injective i) {r : R} (hr : i r ≠ 0) {T : Type} [CommRing T]
    {g g' : awayRing i r →+* T} (h : ∀ a, g (toAway i r a) = g' (toAway i r a)) : g = g' :=
  letI := (toAway i r).toAlgebra
  haveI := isLocalization_awayRing hi hr
  IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext h)
end GlobalTheory.Specialise
