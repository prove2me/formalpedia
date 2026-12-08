-- Prove2me | solution 1 for GlobalTheory.BlockTypeSplit.typeVec_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:26:19.940171+00:00
-- url     : https://prove2.me/submissions/7bc2738a-a223-4b52-8208-89b8912b0a71

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_b1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfRepIsoLeft
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIrreducibleTwist
import Definitions.hex_48.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParahoricBlockTypeVectorCuspidalSupportTameCharaStatement
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSplitExactTwistCountProductStatement
import Definitions.hex_87.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalTwistOfBlockTypeVectorStatement
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeviRepParabolicCharStatement
import Definitions.hex_9b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLeviBlockEigenvectorAtIdentityStatement
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InSupportMulUnramifiedCharOfIntegralEigenvectorStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactorStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterOfPolynomialOfCuspidalLabelStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionLabelOfLabelMapLabelStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedParahoricBlockVectorOfIdempotentStatement
import Definitions.hex_d7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterParahoricInvariantStatement
import Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetSubquotientDetCharacterFactorsIntegralStatement
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetSubquotientFirstFactorOfEmptySecondBlockStatement
import Definitions.hex_d2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionEmptySecondIsSubquotientFirstStatement
import Definitions.hex_3c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRepresentationTwoReindexingsStatement
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapOfLevelTypeVectorStatement
import Definitions.hex_c0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParabolicTypeVectorOfEquivariantMapStatement
import Definitions.hex_cb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardTypeVectorOfParabolicTypeVectorStatement
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdParabolicTwistedTraceSumNeZeroOfVectorStatement
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleHarishChandraOfStdTraceNeZeroStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleDetTwistOfStdTraceTwoBlockStatement
import Definitions.hex_02.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLabelRootOfHarishChandraConstituentStatement
import Definitions.hex_d2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTameCharacterStatement
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitLocalOfGreen
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_2d.hex_76.Thm_GlobalTheory_LevelType_TypeVec_factor
import Theorems.hex_a4.hex_91.Thm_GlobalTheory_LevelType_TypeVec_up
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_40.hex_a7.Thm_GlobalTheory_MemLoc_KerAll_factor
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BlockTypeSplit
open ValuativeRel Polynomial
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {p : ℕ} [Fact p.Prime] {r t : ℕ}
namespace GlobalTheory.BlockTypeSplit
theorem _root_.solution {X : Bool → Type} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
    (ρ : ∀ j, Representation ℂ (GL (Two (Fin r) (Fin t) j) F) (X j)) (hρ : ∀ j, IsSmooth (ρ j))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (Levi F (Two (Fin r) (Fin t))) Y}
    (h : IsSubquotient τ (piTensor ρ)) {z : MonoidAlgebra ℂ (GL (Fin r) (ZMod p))} {w : Y}
    (hw : TypeVec (n := Fin r) (τ.comp (MonoidHom.mulSingle (fun j => GL (Two (Fin r) (Fin t) j) F) false)) z w) :
    ∃ x, TypeVec (n := Fin r) (ρ false) z x := by
  obtain ⟨y, hy⟩ := TypeVec.up (n := Fin r)
    (π := (piTensor ρ).comp (MonoidHom.mulSingle (fun j => GL (Two (Fin r) (Fin t) j) F) false))
    (isSmooth_comp (isSmooth_piTensor hρ) _ (continuous_mulSingle (A := fun j => GL (Two (Fin r) (Fin t) j) F) false))
    (GlobalTheory.CuspRep.ParLaws.isSubquotient_comp h _) hw
  exact TypeVec.factor (m := Two (Fin r) (Fin t)) ρ false hy
end GlobalTheory.BlockTypeSplit
