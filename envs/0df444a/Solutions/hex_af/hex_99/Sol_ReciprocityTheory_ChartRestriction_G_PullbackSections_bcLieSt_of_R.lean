-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcLieSt_of_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:13.151744+00:00
-- url     : https://prove2.me/submissions/69e83330-46d3-4920-b834-9f81520de440

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField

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
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (h : BcLieRSt Xo c) : BcLieSt Xo c := by
  intro p T _ _ ψ y τ w hw he
  exact h p T ψ y τ w hw he
end ReciprocityTheory.ChartRestriction.G.PullbackSections
