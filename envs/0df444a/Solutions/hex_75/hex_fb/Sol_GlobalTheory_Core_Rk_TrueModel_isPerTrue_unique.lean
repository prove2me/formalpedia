-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TrueModel.isPerTrue_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:18:29.739646+00:00
-- url     : https://prove2.me/submissions/4b31da6e-7fa8-4b0a-b4a2-5f4b7b6604e5

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvLgCanonical
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivHermitianFrameNormAtComplexPlaceStatement
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDefStatement
import Definitions.hex_e4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandInsStatement
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCombOfMemClosureFinset
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AmbIsTrueOfAmbTrue
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrueModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.Core.Rk.TrueModel
theorem _root_.solution {u : B.Word} {j e e'} (h : IsPerTrue I l u j e) (h' : IsPerTrue I l u j e') : e = e' :=
  LinearMap.ext fun x => LinearMap.ext fun z => B.embLL.injective ((h x z).trans (h' x z).symm)
end GlobalTheory.Core.Rk.TrueModel
