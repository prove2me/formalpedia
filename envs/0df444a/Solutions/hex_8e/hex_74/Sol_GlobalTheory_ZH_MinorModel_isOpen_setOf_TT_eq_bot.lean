-- Prove2me | solution 1 for GlobalTheory.ZH.MinorModel.isOpen_setOf_TT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:38:04.577992+00:00
-- url     : https://prove2.me/submissions/e18e44eb-0b96-4241-94d9-8aed4594e8d2

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsRegular
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_4d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAtTestOfCen
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSupIIffAndHHEqKer
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FFTTNeZero
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemNormWeightSumLeExpOfTestStatement
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializesStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTupleStatement
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPointStatement
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModelStatement
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMemStatement
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDualBundleGeneratorsAllThetaTestsStatement
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsRegularAndUnitIffToric
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinors
import Theorems.hex_42.hex_7f.Thm_GlobalTheory_ZH_MinorModel_finite_Gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.MinorModel
theorem _root_.solution (M : RatModel o Ω) : IsOpen {x | S.TT M x = ⊥} := by
  haveI := finite_Gam S
  refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨⋂ i ∈ S.supI M x, {z | M.Div S.th i z}, fun z hz => ?_,
    (Set.toFinite _).isOpen_biInter fun i _ => M.isOpen_setOf_div S.th i, Set.mem_iInter₂.2 fun i hi => hi⟩
  have hle : S.HH M x ≤ S.HH M z := AddSubgroup.closure_mono fun i hi => Set.mem_iInter₂.1 hz i hi
  have hx' : S.TT M x = ⊥ := hx
  exact eq_bot_iff.2 fun a ha => hx' ▸ fun h hh => ha h (hle hh)
end GlobalTheory.ZH.MinorModel
