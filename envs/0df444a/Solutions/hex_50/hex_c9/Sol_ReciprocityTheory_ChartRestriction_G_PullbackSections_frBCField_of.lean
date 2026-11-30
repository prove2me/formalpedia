-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.frBCField_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:10.702286+00:00
-- url     : https://prove2.me/submissions/295d2429-f953-43cd-ad53-f80c842031c9

import Definitions.hex_ad.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeC
import Definitions.hex_27.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThValDescIn
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrBCField
import Theorems.hex_ec.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_bcPtAny

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt)
    (hL : BcLieAnySt Xo c) : FrBCFieldSt Xo c := by
  intro S _ _ y K _ _ ψ
  exact ⟨bcPtAny hS hT hL ψ y, frMap_bcPtAny hS hT hL ψ y⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
