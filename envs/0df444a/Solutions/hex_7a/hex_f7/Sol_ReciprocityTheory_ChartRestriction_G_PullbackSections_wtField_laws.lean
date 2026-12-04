-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtField_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:56.57103+00:00
-- url     : https://prove2.me/submissions/7ad26adb-6176-45d4-acf9-440056c8f842

import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ec.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeI
import Definitions.hex_ba.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TanAddPf
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
import Definitions.hex_eb.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RdIndepOf
import Definitions.hex_76.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AdelicContinuousOfUniform
import Definitions.hex_70.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrameLaws
import Theorems.hex_59.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcGenR
import Theorems.hex_8a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcLieR
import Theorems.hex_c6.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tanAdd_holds
import Theorems.hex_f0.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtField_of_bcR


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
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable (c : Coeff l)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z)) :
    WtField Xo c :=
  wtField_of_bcR hW (tanAdd_holds Xo) (bcGenR hS hT c) (bcLieR c)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
