-- Prove2me | solution 1 for GlobalTheory.FlipReps.flip_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:48:26.599932+00:00
-- url     : https://prove2.me/submissions/a81349a7-530a-4fd3-b070-554e2446c82b

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceModelIndicatorEqMean
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardDivisionPointsModHalfLatticeFinsetSumStatement
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardDivisionPointsHalfSplitPlaceNormPowStatement
import Definitions.hex_82.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsNormMaxPowDividingConjugatePlaceStatement
import Definitions.hex_09.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointRepsConjugateHalfModLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a4.hex_46.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_half
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_05.hex_b5.Thm_Formalism_L2_Col_modP_mk_rep
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b0.hex_18.Thm_GlobalTheory_DivPtFourier_mk_rep
import Theorems.hex_ca.hex_89.Thm_GlobalTheory_DivPtFourier_rep_injective
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_FourthRootStd_half
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_IdemOrth_idemAt_orth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a5.hex_d5.Thm_GlobalTheory_LevelSeries_flipIdx_ne_zero
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_3f.hex_da.Thm_GlobalTheory_MovedIdem_isIdemAt_conj
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_f6.hex_b0.Thm_GlobalTheory_SphPar_FrobFam_eq
import Theorems.hex_7b.hex_8e.Thm_GlobalTheory_SphPar_IsPar_eq
import Theorems.hex_a3.hex_fa.Thm_GlobalTheory_SphPar_ParGL_eq
import Theorems.hex_d7.hex_7d.Thm_GlobalTheory_SphPar_ParU_eq
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_3c.hex_6e.Thm_GlobalTheory_T_absNorm_maxPowDividing_conjugatePlace
import Theorems.hex_83.hex_33.Thm_GlobalTheory_T_card_divisionPointsModHalfLattice_finset_sum
import Theorems.hex_3b.hex_e4.Thm_GlobalTheory_T_card_divisionPoints_half_split_place_norm_pow
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_6b.hex_04.Thm_GlobalTheory_Tow_idemAt_orth
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FlipReps
namespace GlobalTheory.FlipReps
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (f₀ : WO V W → ℂ), VacPair ψ θ V W χV χW om ΛV ΛW sW f₀ → ∀ (T : Finset (Formalism.L2.DIV.Pl D.host.E)) (m : ℕ) (eT : AE D), IsIdemSum eT T → Odd m → Nat.Coprime m (GlobalTheory.Tow.badN D) → (∀ PP ∈ T, ((m : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → ∃ Y : Finset (WO V W), (∀ y ∈ Y, IsHalf (cA D eT) y ∧ m • y ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True)) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y - y' ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) → y = y') ∧ (∀ y : WO V W, IsHalf (cA D eT) y → m • y ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) → ∃ y' ∈ Y, y - y' ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True)) ∧ Y.card = flipIdx V W T m := by
  intro D ψ θ V W χV χW om ΛV ΛW sW f₀ hP T m eT hT hm hcop hmT
  obtain ⟨-, -, -, -, hSV, hSW, -⟩ := hP
  have hm0 : 0 < m := hm.pos
  obtain ⟨⟨es, hes, hsum⟩, -⟩ := hT
  set Λ := latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) with hΛ
  have hcard : Nat.card (GlobalTheory.DivPtFourier.DQ Λ (cA D eT) m) = flipIdx V W T m := by
    have hc' : cA D eT = ∑ PP ∈ T, cA D (es PP) := by rw [hsum, map_sum]
    rw [hc', GlobalTheory.T.card_divisionPointsModHalfLattice_finset_sum Λ (fun c hc u hu => GlobalTheory.PlaceModelSum.idem_smul_latO hc hu) T (fun PP => cA D (es PP)) ?_ ?_ m]
    · unfold flipIdx
      refine Finset.prod_congr rfl fun PP hPP => ?_
      have hi : Formalism.L2.NTheta.IsIdemAt (cA D (es PP)) (Formalism.L2.DIV.conjPl PP) :=
        GlobalTheory.MovedIdem.isIdemAt_conj (hes PP hPP) fun _ => Iff.rfl
      rw [GlobalTheory.T.card_divisionPoints_half_split_place_norm_pow D V W ΛV ΛW hSV hSW _ _ hi m hm0, GlobalTheory.T.absNorm_maxPowDividing_conjugatePlace]
    · intro i hi; rw [← map_mul, (hes i hi).1.1]
    · intro i hi j hj hij; rw [← map_mul, GlobalTheory.Tow.idemAt_orth (hes i hi) (hes j hj) hij, map_zero]
  have hfin : Finite (GlobalTheory.DivPtFourier.DQ Λ (cA D eT) m) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact flipIdx_ne_zero V W T hm0.ne')
  letI := Fintype.ofFinite (GlobalTheory.DivPtFourier.DQ Λ (cA D eT) m)
  have hhalf : ∀ y : WO V W, cA D eT • y = y → IsHalf (cA D eT) y := fun y hy =>
    (GlobalTheory.PlaceModel.isHalf_iff V W).2 ((GlobalTheory.PlaceModel.mem_half V W).2 hy)
  have hhalf' : ∀ y : WO V W, IsHalf (cA D eT) y → cA D eT • y = y := fun y hy =>
    (GlobalTheory.PlaceModel.mem_half V W).1 ((GlobalTheory.PlaceModel.isHalf_iff V W).1 hy)
  refine ⟨Finset.univ.image (fun q : GlobalTheory.DivPtFourier.DQ Λ (cA D eT) m =>
    ((GlobalTheory.DivPtFourier.rep q : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W)), ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨hhalf _ (GlobalTheory.DivPtFourier.rep q).2.1, (GlobalTheory.DivPtFourier.rep q).2.2⟩
  · intro y hy y' hy' hyy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hy'
    have hqq : q' = q := by
      rw [← GlobalTheory.DivPtFourier.mk_rep q, ← GlobalTheory.DivPtFourier.mk_rep q', QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      refine ⟨?_, ?_⟩
      · have : ((-GlobalTheory.DivPtFourier.rep q' + GlobalTheory.DivPtFourier.rep q : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W) =
            ((GlobalTheory.DivPtFourier.rep q : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W) -
              ((GlobalTheory.DivPtFourier.rep q' : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W) := by
          push_cast; abel
        rw [this]; exact hyy
      · exact (GlobalTheory.PlaceModel.half V W (cA D eT)).add_mem ((GlobalTheory.PlaceModel.half V W (cA D eT)).neg_mem
          ((GlobalTheory.PlaceModel.mem_half V W).2 (GlobalTheory.DivPtFourier.rep q').2.1))
          ((GlobalTheory.PlaceModel.mem_half V W).2 (GlobalTheory.DivPtFourier.rep q).2.1)
    rw [hqq]
  · intro y hy hmy
    have hyd : y ∈ GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m := ⟨hhalf' y hy, hmy⟩
    set q : GlobalTheory.DivPtFourier.DQ Λ (cA D eT) m := QuotientAddGroup.mk (⟨y, hyd⟩ : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have h := GlobalTheory.DivPtFourier.mk_rep q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have : ((-GlobalTheory.DivPtFourier.rep q + ⟨y, hyd⟩ : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W) =
        y - ((GlobalTheory.DivPtFourier.rep q : ↥(GlobalTheory.DivPtFourier.divPts Λ (cA D eT) m)) : WO V W) := by
      push_cast; abel
    rw [← this]; exact h.1
  · rw [Finset.card_image_of_injective _ GlobalTheory.DivPtFourier.rep_injective, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
end GlobalTheory.FlipReps
