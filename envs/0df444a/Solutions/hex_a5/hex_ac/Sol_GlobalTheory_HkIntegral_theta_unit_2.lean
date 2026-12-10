-- Prove2me | solution 2 for GlobalTheory.HkIntegral.theta_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:18:15.916815+00:00
-- url     : https://prove2.me/submissions/8e54b6cd-cce2-40ec-975f-bc5072a096e4

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsExtensionAllModelsUniformized
import Definitions.hex_5e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorel
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralIff
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_3b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonalityStatement
import Definitions.hex_52.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModelStatement
import Definitions.hex_64.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtensionStatement
import Definitions.hex_60.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieLatticeOntoStatement
import Definitions.hex_71.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIffStatement
import Definitions.hex_40.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumSymmetricTranslatesThetaPullbackExtendsStatement
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsExtPairStatement
import Definitions.hex_03.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSqStatement
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChangeStatement
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceIsTranslSumStatement
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FibreIsogenyPairDefinedOverFiniteSubextensionStatement
import Definitions.hex_f0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIffStatement
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegralStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignatureStatement
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieImageCompatibleWithBaseChangeStatement
import Definitions.hex_ac.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsProperModelOfExtendsFibreIsogenyStatement
import Definitions.hex_02.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramedPointDescendsFiniteSubextensionStatement
import Definitions.hex_bc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodReductionStableValuationRingExtensionStatement
import Definitions.hex_f4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitNatCastUp
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_HkIntegral_HkOver_up
import Theorems.hex_59.hex_b1.Thm_GlobalTheory_HkIntegral_frBor_map
import Theorems.hex_ff.hex_62.Thm_GlobalTheory_HkIntegral_theta_low
import Theorems.hex_bb.hex_d8.Thm_GlobalTheory_HkIntegral_theta_high
import Theorems.hex_66.hex_10.Thm_GlobalTheory_HkIntegral_isUnit_natCast_up
import Theorems.hex_48.hex_76.Thm_GlobalTheory_HkIntegral_exists_intFr_up
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_51.hex_82.Thm_GlobalTheory_IntegralFrameCheck_vV_algebraMap_nonneg
import Theorems.hex_10.hex_87.Thm_GlobalTheory_IntegralPull_exists_ext_all_models_uniformised
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HkIntegral
open GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {T : CDVR} {io : c.F →+* T.Fr} {p : ℕ}
namespace GlobalTheory.HkIntegral
theorem _root_.solution (hpp : p.Prime) (hp : IsUnit (p : T.V)) (hT : T.FinRes) (y y' : IntFr Xo c T io) :
    letI := io.toAlgebra
    ∀ (z : FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), HkOver p y.1 z → FrBor t y'.1 z →
      vV T.V (t none : T.Fr) = 0 := by
  letI := io.toAlgebra
  intro z t h hb
  apply le_antisymm
  · obtain ⟨T', io', y₁', e, -, he, hU, φ, hφ, hm'⟩ :=
      GlobalTheory.IntegralPull.exists_ext_all_models_uniformised E H Dw l Xo c T io y' hT
    letI := io'.toAlgebra
    obtain ⟨y₁, hm⟩ := exists_intFr_up he φ hφ y
    obtain ⟨z₁, hz⟩ := exists_frMap φ z
    have := theta_high hpp (isUnit_natCast_up hp φ.toRingHom hφ) y₁ y₁' hU z₁ _ (h.up φ hpp.pos hm hz)
      (frBor_map φ hb hm' hz)
    have e₁ : vV T'.V (φ (t none)) ≤ 0 := this
    rw [hφ _ (t none).ne_zero] at e₁
    exact nonpos_of_mul_nonpos_right e₁ (by exact_mod_cast he)
  · obtain ⟨T', io', y₁, e, -, he, hU, φ, hφ, hm⟩ :=
      GlobalTheory.IntegralPull.exists_ext_all_models_uniformised E H Dw l Xo c T io y hT
    letI := io'.toAlgebra
    obtain ⟨y₁', hm'⟩ := exists_intFr_up he φ hφ y'
    obtain ⟨z₁, hz⟩ := exists_frMap φ z
    obtain ⟨b, hb'⟩ := theta_low (isUnit_natCast_up hp φ.toRingHom hφ) y₁ y₁' hU z₁ _ (h.up φ hpp.pos hm hz)
      (frBor_map φ hb hm' hz)
    have e₁ : 0 ≤ vV T'.V (φ (t none)) := by
      have := GlobalTheory.IntegralFrameCheck.vV_algebraMap_nonneg (K' := T'.Fr) b
      rwa [hb'] at this
    rw [hφ _ (t none).ne_zero] at e₁
    exact nonneg_of_mul_nonneg_right e₁ (by exact_mod_cast he)
end GlobalTheory.HkIntegral
