-- Prove2me | solution 1 for GlobalTheory.LetterLen.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:22.088985+00:00
-- url     : https://prove2.me/submissions/b136821a-b6f5-428f-b413-a5b483aa5cb6

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SplitBaseChange
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_21.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LetterSquaredLengthLeFlowHeight
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_ArcQBC_dual_base
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LetterLen
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : DegPre A}
  {D₁ : DegPre A'} (p : IsPullDeg f D₀ D₁)
namespace GlobalTheory.LetterLen
theorem _root_.solution (v : epsR A ⟶ D₀.P.A) (hv : IsTangent v) :
    ∃ v₁ : epsR A' ⟶ D₁.P.A, v₁.left ≫ prj p = spMap (dualMap f) ≫ v.left ∧ IsTangent v₁ := by
  have gp := pull_grp p
  have w : (spMap (dualMap f) ≫ v.left) ≫ D₀.P.A.hom = (epsR A').hom ≫ spMap f := by
    rw [Category.assoc, Over.w, ArcQBC.dual_base]
  have e := gp.1.lift_fst _ _ w
  exact ⟨Over.homMk (gp.1.lift _ _ w) (gp.1.lift_snd _ _ w), e, IsVecOver.isTangent gp e hv⟩
end GlobalTheory.LetterLen
