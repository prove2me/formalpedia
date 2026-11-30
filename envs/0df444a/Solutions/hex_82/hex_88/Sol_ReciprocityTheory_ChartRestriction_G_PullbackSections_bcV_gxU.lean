-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcV_gxU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:48:09.132143+00:00
-- url     : https://prove2.me/submissions/d679a84e-4c45-4b68-8221-3744fd958f73

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_60.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxV_gxU
import Theorems.hex_ce.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_fst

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
  {Xo : Moduli Dw l}
variable {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : bcV ψ x ≫ pullback.fst _ _ ≫ gxU x = bcPm ψ x := by
  rw [← Category.assoc, bcV_fst, Category.assoc, gxV_gxU, Category.comp_id]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
