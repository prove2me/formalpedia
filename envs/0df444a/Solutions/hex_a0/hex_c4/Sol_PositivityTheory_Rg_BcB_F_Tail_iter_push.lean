-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.iter_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:52.202727+00:00
-- url     : https://prove2.me/submissions/52fc174b-0ab5-4359-95cf-4f4efaa6950d

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_2c.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditiveStatement
import Definitions.hex_8c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTripleStatement
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportProductQuotientStatement
import Definitions.hex_66.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumCosetSmulLinear
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSumInvariantStatement
import Definitions.hex_86.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetFiniteStatement
import Definitions.hex_ae.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleParabolicInductionStatement
import Definitions.hex_7c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalFixedTensorStatement
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsJointEigenvectorNonzeroStatement
import Definitions.hex_6d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativeCharacterOnConeStatement
import Definitions.hex_ee.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdRelIndexNeZeroStatement
import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_JR_WeilProd_TensorTest_map_sum
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_0b.hex_62.Thm_GlobalTheory_T_hecke_sum_invariant
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace Γ]
namespace PositivityTheory.Rg.BcB.F.Tail
theorem _root_.solution {X : Type} [AddCommGroup X] [Module ℂ X]
    (R : Representation ℂ Γ X) (S : Submodule ℂ X) (ρ : Representation ℂ Γ V) (Lj : X →ₗ[ℂ] V)
    (hS : ∀ g, ∀ x ∈ S, R g x ∈ S) (hL : ∀ g, ∀ x ∈ S, SmVec R x → Lj (R g x) = ρ g (Lj x))
    (I : Subgroup Γ) (hI : IsOpen (I : Set Γ)) (f : Γ → ℂ)
    (hfin : (Function.support fun q : Γ ⧸ I => f q.out).Finite)
    (hbi : ∀ k ∈ I, ∀ g, f (k * g) = f g ∧ f (g * k) = f g) (κ : ℂ) (A : X → X)
    (hA : ∀ F, (∀ k ∈ I, R k F = F) → A F = κ • ∑ᶠ q : Γ ⧸ I, f q.out • R q.out F)
    (G : X) (hGS : G ∈ S) (hGI : ∀ k ∈ I, R k G = G) : ∀ r : ℕ,
    A^[r] G ∈ S ∧ (∀ k ∈ I, R k (A^[r] G) = A^[r] G) ∧
      Lj (A^[r] G) = (fun v => κ • ∑ᶠ q : Γ ⧸ I, f q.out • ρ q.out v)^[r] (Lj G) := by
  intro r
  induction r with
  | zero => exact ⟨hGS, hGI, rfl⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hsm : SmVec R (A^[r] G) := ⟨I, hI, (mem_fixed_iff' R I _).2 h2⟩
    have hfix := GlobalTheory.T.hecke_sum_invariant Γ X R I f hfin hbi (A^[r] G) h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hA _ h2, ← h3]
    refine ⟨?_, ?_, ?_⟩
    · apply S.smul_mem
      rw [hsum_eq R I f hfin.coe_toFinset.ge]
      exact S.sum_mem fun q _ => S.smul_mem _ (hS _ _ h1)
    · intro k hk
      rw [map_smul, hfix k hk]
    · rw [map_smul, hsum_eq R I f hfin.coe_toFinset.ge, hsum_eq ρ I f hfin.coe_toFinset.ge, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, hL _ _ h1 hsm]
end PositivityTheory.Rg.BcB.F.Tail
