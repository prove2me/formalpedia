-- Prove2me | solution 1 for GlobalTheory.NonIntegralFrameExample.all_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:11:59.56412+00:00
-- url     : https://prove2.me/submissions/b49e372c-2a50-4d9a-937d-20e8af7744f8

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_6f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralLatticeStructureUnique
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_NonIntegralFrameExample_spread_holds
import Theorems.hex_7e.hex_e8.Thm_Formalism_L2_Pj_intFrames
import Theorems.hex_52.hex_2b.Thm_Formalism_L2_Pj_lieFree
import Theorems.hex_39.hex_5e.Thm_Formalism_L2_Pj_thetaFrame_of
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.NonIntegralFrameExample
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ThetaFrameCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.NonIntegralFrameExample
theorem _root_.solution : IntFramesSt Xo c ∧ LieFreeSt Xo c ∧ SpreadSt Xo c :=
  ⟨intFrames Xo c Out.CubePf.cubePull (lieFree Xo c) (thetaFrame_of Xo c GlobalTheory.abelianSchemeLaws_all.2.secTwist)
    (spread_holds Xo c), lieFree Xo c, spread_holds Xo c⟩
end GlobalTheory.NonIntegralFrameExample
