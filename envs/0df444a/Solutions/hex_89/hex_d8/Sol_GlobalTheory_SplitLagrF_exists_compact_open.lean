-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.exists_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:57.778426+00:00
-- url     : https://prove2.me/submissions/066394b1-3495-4da2-975a-f44a2b0ece97

import Mathlib
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacterIm
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Definitions.hex_11.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceAt
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactShellNsmul
import Definitions.hex_c1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatricesDiscreteCocompactAdelicMatrixSpa
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticTraceFormAlternatingSwap
import Definitions.hex_b5.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsCompactOfFinite
import Theorems.hex_99.hex_cd.Thm_GlobalTheory_SplitLagrF_isClosed_conjHalf
import Theorems.hex_23.hex_da.Thm_GlobalTheory_SplitLagrF_projH_coe
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_SplitLagrF_continuous_projH
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_5c.hex_7b.Thm_GlobalTheory_AdelicMatrixLatticeF_lattice
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_cd.hex_0f.Thm_GlobalTheory_PlaceCoordsF_coords_at_place
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution {e : AEF F E} (he : IsSplitIdemF σ e) :
    ∃ K : AddSubgroup (conjHalf σ e nS nT), IsOpen (K : Set (conjHalf σ e nS nT)) ∧
      IsCompact (K : Set (conjHalf σ e nS nT)) := by
  obtain ⟨i1, i2, i3, i4, -⟩ := GlobalTheory.AdelicMatrixLatticeF.lattice F E nS nT
  obtain ⟨he1, he2, v, ε, hpl, hsum⟩ := id he
  obtain ⟨N, Φ, hΦc, -, hΦr⟩ := GlobalTheory.PlaceCoordsF.coords_at_place F E v ε hpl nS nT
  haveI := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F v
  have hcc : cAF σ e * cAF σ e = cAF σ e := by rw [← map_mul, he1]
  let J : (Fin N → v.adicCompletion F) →+ conjHalf σ e nS nT := (projH σ nS nT he1).comp Φ
  have hJ : Continuous J := (continuous_projH he1).comp hΦc
  have hJs : Function.Surjective J := fun y => by
    obtain ⟨t, ht⟩ := hΦr y.1 fun i j => by
      rw [← hsum, ← y.2 i j]
      linear_combination (y.1 i j) * he2 + (y.1 i j) * hcc
    exact ⟨t, by show projH σ nS nT he1 (Φ t) = y; rw [ht, projH_coe]⟩
  haveI : LocallyCompactSpace (conjHalf σ e nS nT) :=
    (isClosed_conjHalf e).isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : T2Space (conjHalf σ e nS nT) := inferInstance
  haveI : R1Space (conjHalf σ e nS nT) := T2Space.r1Space
  haveI : BaireSpace (conjHalf σ e nS nT) := BaireSpace.of_t2Space_locallyCompactSpace
  have hopen : IsOpenMap J := AddMonoidHom.isOpenMap_of_sigmaCompact J hJs hJ
  let Bl : AddSubgroup (Fin N → v.adicCompletion F) :=
    { carrier := Metric.closedBall 0 1
      add_mem' := fun {a b} ha hb => by
        rw [mem_closedBall_zero_iff] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := Metric.mem_closedBall_self zero_le_one
      neg_mem' := fun {a} ha => by
        rw [mem_closedBall_zero_iff] at ha ⊢
        rwa [norm_neg] }
  refine ⟨Bl.map J, ?_, ?_⟩
  · rw [AddSubgroup.coe_map]
    exact hopen _ (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero)
  · rw [AddSubgroup.coe_map]
    exact (isCompact_closedBall 0 1).image hJ
end GlobalTheory.SplitLagrF
