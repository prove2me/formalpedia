-- Prove2me | solution 1 for GlobalTheory.Mem.Top.GrpTrue.eSerTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:22.178829+00:00
-- url     : https://prove2.me/submissions/4bcc774f-660d-4458-9303-35fdf056c4eb

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
attribute [local instance] factType
open GlobalTheory.Mem.Top.GrpTrue
variable {B : Base} {C C' : Cols B} {W : RowsRest B C} {W' : RowsRest B C'} {N : NStage B C W} {N' : NStage B C' W'}
  {f : Fr B.toPre}
namespace GlobalTheory.Mem.Top.GrpTrue
theorem _root_.solution (h : GrpTrue N f) (V : DivStage B C W) (S : SStage B C W) (G : GJStage B C) :
    ESerTie (assemble B C W V S N G) :=
  fun k => ⟨labDat (B.host.g k), (h.teich k).symm, h.ser k⟩
end GlobalTheory.Mem.Top.GrpTrue
