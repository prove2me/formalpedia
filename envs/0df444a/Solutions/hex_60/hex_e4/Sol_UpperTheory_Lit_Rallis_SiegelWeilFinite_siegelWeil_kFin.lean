-- Prove2me | solution 1 for UpperTheory.Lit.Rallis.SiegelWeilFinite.siegelWeil_kFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:32.317942+00:00
-- url     : https://prove2.me/submissions/818a7e13-77a6-4b77-ba50-35de5077d2b0

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionIntegrableAndContinuous
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepPreservesFockDegreeOfCommuteCartan
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartan
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableThetaKernelWeilRange
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevSeminormWeilThetaPolynomialInHeight
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPair
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMulConjCuspFormIntegrableOn
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_07.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightIoLe
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSiegelWeilSectionMemDegeneratePrincipalS
import Definitions.hex_94.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawFubiniTwoLiftsModerateGrowthKernels
import Definitions.hex_56.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelModerateGrowthBothVariables
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingZetaValueAtEisensteinHolomorphicPoint
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsRapidDecay
import Definitions.hex_11.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsArchimedeanKFiniteStarCompMem
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_9b.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_GraphRelationExtendsFromFockVectorsToKFinite
import Theorems.hex_b8.hex_15.Thm_UpperTheory_Lit_Rallis_T_graphRelation_extends_from_fockVectors_to_kFinite
import Theorems.hex_5b.hex_a4.Thm_UpperTheory_Lit_Rallis_SiegelWeilFinite_valuePairs_graph
import Theorems.hex_44.hex_53.Thm_UpperTheory_Lit_Rallis_SiegelWeilFinite_frame_sq
import Theorems.hex_73.hex_69.Thm_UpperTheory_Lit_Rallis_SiegelWeilFinite_thetaMean_add
import Theorems.hex_1c.hex_55.Thm_UpperTheory_Lit_Rallis_SiegelWeilFinite_thetaMean_smul
import Theorems.hex_d2.hex_f5.Thm_UpperTheory_Lit_Rallis_SiegelWeilFinite_thetaMean_om
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_cd.hex_a0.Thm_GlobalTheory_Core_Rk_IP_Cartan_cartan_dbl
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_55.hex_84.Thm_GlobalTheory_Doubling_IsMaj_isCartanInv
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d7.hex_8b.Thm_GlobalTheory_Ker_ONBasis_isCartanInv
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_e3.hex_67.Thm_GlobalTheory_ThetaDens_sobCont_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_3a.hex_fb.Thm_GlobalTheory_WeilThetaInt_integrable_thetaKO
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_3e.hex_d3.Thm_UpperTheory_Lit_Rallis_T_absThetaIntegral_le_sobolevSeminorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.SiegelWeilFinite
open GlobalTheory
variable {D : D7}
variable {D : D7} {A B : HSp D}
namespace UpperTheory.Lit.Rallis.SiegelWeilFinite
theorem _root_.solution : GlobalTheory.Published.SiegelWeilUnitaryConvergent → GlobalTheory.Published.WeilThetaConvergence → ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χ : (AE D)ˣ →* Circle) (om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)), IsWeilDatumO ψ (dblSp A) B 1 χ om → A.rank < B.rank → B.rank ≤ 2 * A.rank → A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank → ∀ a : GL (Fin A.rank) (AE D), IsMaj A a → HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) → ∀ θ : InfFam D, IsInfFam θ → ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ m : Measure (GA D B), m.IsHaarMeasure → ∀ f, IsThetaFunO ψ (dblSp A) B f → IsKFinVec om (Khat A a) f → EisValueAt A (flat A a (swSec A B om ν 𝓨 f) (sZero A B)) (sZero A B) (GlobalTheory.ThetaMean.thetaMean om m f) := by
  intro hSW hWc D ψ A B χ om hW hAB hBA hwitt a ha hI θ hθ ν 𝓨 hν m hm f hf hK
  obtain ⟨μ, 𝓕, hμ⟩ := GlobalTheory.Size.exists_isCovolOne (dblSp A) B
  have h1 : 1 ≤ A.rank := by omega

  obtain ⟨hsS, hcomm⟩ := GlobalTheory.Core.Rk.IP.Cartan.cartan_dbl D θ A (GlobalTheory.Doubling.frameInv θ A a) a hθ
    (fun τ => ha.isCartanInv hθ τ) (fun τ => frame_sq hθ ha τ)
  obtain ⟨b, hb⟩ := GlobalTheory.Doubling.exists_isMaj B
  have hsB : ∀ τ, IsCartanInv (gramAt D B τ) (GlobalTheory.Doubling.frameInv θ B b τ) := fun τ => hb.isCartanInv hθ τ

  have hi : ∀ f, IsThetaFunO ψ (dblSp A) B f → ∀ g,
      Integrable (AutomorphicL2Unitary.descend (GQ B) fun h => thetaKO om g h f) (autMeasure B m) :=
    fun f hf g => GlobalTheory.WeilThetaInt.integrable_thetaKO hWc D A B m hm h1 (Or.inr hwitt) ψ χ om hW f hf g

  have hint := UpperTheory.Lit.Rallis.T.absThetaIntegral_le_sobolevSeminorm D ψ (dblSp A) B 1 χ om hW θ hθ μ 𝓕 hμ m hm id (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (sobCont_id ψ θ μ 𝓕) (fun _ _ _ => rfl) (fun f hf => hi f hf 1)
  have hbdd : SobBdd ψ θ μ 𝓕 fun f x => ‖GlobalTheory.ThetaMean.thetaMean om m f x‖ₑ := by
    intro U hU K hK'
    obtain ⟨d, C, hC⟩ := hint U hU K hK'
    refine ⟨d, ‖((autMeasure B m).real Set.univ)⁻¹‖₊ * C, fun f hf x hx => ?_⟩
    calc ‖GlobalTheory.ThetaMean.thetaMean om m f x‖ₑ
        ≤ ‖((autMeasure B m).real Set.univ)⁻¹‖ₑ *
            ∫⁻ q, ‖AutomorphicL2Unitary.descend (GQ B) (fun h => thetaKO om x h f) q‖ₑ ∂autMeasure B m := by
          rw [GlobalTheory.ThetaMean.thetaMean, average_eq, enorm_smul]
          gcongr
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ ‖((autMeasure B m).real Set.univ)⁻¹‖ₑ * (C * sobO ψ θ μ 𝓕 d f) := by
          gcongr; exact hC f hf x hx
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc, enorm_eq_nnnorm]
  have key := UpperTheory.Lit.Rallis.T.graphRelation_extends_from_fockVectors_to_kFinite D ψ A B χ om hW θ hθ ν 𝓨 hν μ 𝓕 hμ a ha hI _ (GlobalTheory.Doubling.frameInv θ B b) hsS hsB hcomm
    (GlobalTheory.ThetaMean.thetaMean om m) (fun f f' hf hf' => thetaMean_add m hi f f' hf hf')
    (fun c f _ => thetaMean_smul m c f) (fun f _ x g => thetaMean_om m f x g) hbdd
    (valuePairs A a (sZero A B)) (valuePairs_graph a (sZero A B))
    (fun f hF => (hSW D ψ A B hAB hBA hwitt χ om hW a ha hI θ _ _ hθ hsS hsB hcomm ν 𝓨 hν m hm f hF).2) f hf hK
  exact key
end UpperTheory.Lit.Rallis.SiegelWeilFinite
