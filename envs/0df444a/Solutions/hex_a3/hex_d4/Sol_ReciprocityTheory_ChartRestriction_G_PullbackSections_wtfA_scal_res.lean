-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_scal_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:11.911441+00:00
-- url     : https://prove2.me/submissions/b8d0f092-d1d6-447c-9658-db623d25e896

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_94.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_res_res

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
variable {S : Type} [CommRing S]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (x : Sp S ⟶ Xo.X) (a : S) {i j : (PPx x).ι} :
    ((Gx x).presheaf.map (homOfLE (inf_le_left : (PPx x).U i ⊓ (PPx x).U j ≤ (PPx x).U i)).op).hom (scal x a i) =
      ((Gx x).presheaf.map (homOfLE (inf_le_right : (PPx x).U i ⊓ (PPx x).U j ≤ (PPx x).U j)).op).hom
        (scal x a j) := by
  unfold scal ReciprocityTheory.ChartRestriction.G.Out.liftFun
  exact (wtfA_res_res _ _).trans (wtfA_res_res _ _).symm
end ReciprocityTheory.ChartRestriction.G.PullbackSections
