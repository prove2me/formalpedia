-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitAdd.sb_of_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:59.981997+00:00
-- url     : https://prove2.me/submissions/76cab7ec-12a7-4d8a-98ce-5d1e5cfc4810

import Mathlib
import Definitions.hex_3c.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_DictKAOfParts
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_6f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulasStatement
import Definitions.hex_85.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanParametersAddCharUniqueStatement
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompact
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_45.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateOfWhittaker
import Definitions.hex_f6.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditivity
import Theorems.hex_b9.hex_60.Thm_GlobalTheory_CompanionTheory_WhitAdd_isLocallyConstant_finprod
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_0c.hex_6e.Thm_GlobalTheory_AdelicCoordSupport_hasCompactSupport_finprod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_64.hex_9d.Thm_GlobalTheory_PureFinite_hasCompactSupport_finprod
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitAdd
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.IwaAd
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.WhitAdd
theorem _root_.solution {m d : ℕ} {bs : Module.Basis (Fin d) D.host.F D.host.E}
    {g : (Fin m → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ}
    {gv : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F),
      (Fin n → Fin m → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E) → ℂ}
    (h : HeckeCharacterZeroLocus.SiegelWeilU.IsPureFin bs (fun X => g fun i j => X j i) gv) :
    g ∈ GlobalTheory.WeilM.SB (Fin m → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_basis bs
  obtain ⟨hSB, hae, hprod⟩ := h
  let f : (Fin n → Fin m → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ := fun X => ∏ᶠ v, gv v (projV v X)
  have hlc : IsLocallyConstant f := isLocallyConstant_finprod bs gv hSB hae
  have hcs : HasCompactSupport f := GlobalTheory.PureFinite.hasCompactSupport_finprod bs gv hSB hae
  let e : (Fin m → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) ≃ₜ
      (Fin n → Fin m → Af D.host.F ⊗[D.host.F] D.host.E) :=
    { toFun := fun X j i => X i j
      invFun := fun X i j => X j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun j => continuous_pi fun i =>
        (continuous_apply j).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j) }
  have hg : g = f ∘ e := funext fun X => hprod (e X)
  rw [hg]
  exact ⟨hlc.comp_continuous e.continuous, hcs.comp_homeomorph e⟩
end GlobalTheory.CompanionTheory.WhitAdd
