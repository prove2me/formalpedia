-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:42.096137+00:00
-- url     : https://prove2.me/submissions/97af4450-f1a8-47c2-849a-311b140c61d3

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA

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
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hA : TanAddSt Xo) {V : tEps x ⟶ Xo.univ.t.G} (h : IsTanAt x V.left) (a b : S) :
    (wtfA_sO x a ≫ V) * (wtfA_sO x b ≫ V) = wtfA_sO x (a + b) ≫ V := Over.OverMorphism.ext (hA S x V.left h a b _ _ rfl rfl)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
