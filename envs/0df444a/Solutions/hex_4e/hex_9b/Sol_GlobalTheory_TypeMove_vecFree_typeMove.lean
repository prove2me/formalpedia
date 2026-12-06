-- Prove2me | solution 1 for GlobalTheory.TypeMove.vecFree_typeMove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:23:04.69136+00:00
-- url     : https://prove2.me/submissions/d0a90dbb-3489-4816-922d-59696862c298

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_12.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMul
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMem
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_43.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesDisjointTwistPlaces
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetOneMulStdBlockStatement
import Definitions.hex_a7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryLiftDetOneStatement
import Definitions.hex_9a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesDatumMoveToFullRank
import Theorems.hex_18.hex_56.Thm_GlobalTheory_TypeMove_isThetaAt_move
import Theorems.hex_8a.hex_82.Thm_GlobalTheory_TypeMove_om_vac_fix
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_TypeMove_om_vac_fix_prod
import Theorems.hex_53.hex_66.Thm_GlobalTheory_TypeMove_datum_move
import Theorems.hex_1e.hex_cd.Thm_GlobalTheory_TypeMove_inCoefLat_mul
import Theorems.hex_56.hex_ca.Thm_GlobalTheory_TypeMove_typePlace_off_twist
import Theorems.hex_94.hex_99.Thm_GlobalTheory_TypeMove_exists_detOne_mul_std
import Theorems.hex_6b.hex_68.Thm_GlobalTheory_TypeMove_exists_local_lift_detOne
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_f5.hex_45.Thm_GlobalTheory_ParahoricLift_prod_map_single
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_ParahoricLift_redFn_list_prod
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_50.hex_be.Thm_GlobalTheory_SeeConjPlaces_pg_not_isConjPl
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_77.hex_9a.Thm_GlobalTheory_StabLatInv_mem_latO_iff_actO_mem
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_74.hex_a7.Thm_GlobalTheory_TraceLattice_datum_move
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory.TypeMove
namespace GlobalTheory.TypeMove
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ (i : Fin D.R.m), ∀ (ξ : Formalism.L2.Host.HChar D.host.E) (χ : (AE D)ˣ →* Circle) (ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (Q : Finset (Pl D.host.E)) (ω : WeilRep D i) (φ : WO (Vc D i) (Wc D i) → ℂ), KerDat R i ξ χ ξR Q ω φ → ∀ (y₀ : ∀ PP : Pl D.host.E, Matrix (Fin (Vc D i).rank) (Fin (Wc D i).rank) (kP PP)), (∀ PP ∈ R.Pg, (y₀ PP).rank = (Wc D i).rank) → ∀ φ₁, VecOf R i Q (omegaFree R i Q ξR (fun PP : Pl D.host.E => Matrix.of fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0)) φ₁ → ∃ φ', VecOf R i Q (omegaFree R i Q ξR y₀) φ' ∧ ∃ k ∈ GfC (Vc D i), ∃ c : D.what₂.LL, φ' = D.what₂.embLL c • ω (k, 1) φ₁ ∧ IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ ∧ c ≠ 0 ∧ ∀ h ∈ GfC (Vc D i), ∀ w, InCoefLat R i h w → InCoefLat R i (h * k) w := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F hC i ξ χ ξR Q ω φ hK y₀ hy₀ φ₁ hφ₁
  classical
  obtain ⟨hvac, e, hIS, hth⟩ := hφ₁
  obtain ⟨⟨es, hes, -⟩, -⟩ := id hIS
  have hW : IsWeilDatumO R.ψ (Vc D i) (Wc D i) _ _ ω := hK.weil
  have hSV : IsSelfDualC (Vc D i) (R.ΛV i) :=
    GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hC.lev.βV i)
  have hSW : IsSelfDualC (Wc D i) (R.ΛW i) :=
    GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hC.lev.βW i)
  obtain ⟨cV, hBV⟩ := hC.lev.βV i
  obtain ⟨cW, hBW⟩ := hC.lev.βW i
  have hFV : Formalism.L2.DIV.IsFrame (R.βV i) (R.ΛV i) := hBV.1
  have hFW : Formalism.L2.DIV.IsFrame (R.βW i) (R.ΛW i) := hBW.1
  have rV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have rW : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have hlt : (Wc D i).rank < (Vc D i).rank := by
    rw [rV, rW]; have := D.R.t_odd.pos; omega
  have hg : ∀ PP ∈ R.Pg, ∃ g : GL (Fin (Vc D i).rank) (kP PP), Matrix.GeneralLinearGroup.det g = 1 ∧
      g.val * (fun PP : Pl D.host.E => Matrix.of fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0) PP = y₀ PP := fun PP hPP => exists_detOne_mul_std hlt (y₀ PP) (hy₀ PP hPP)
  choose! gm hgdet hgmul using hg
  have hκ : ∀ PP : ↥R.Pg, ∃ κ : GA D (Vc D i), SuppAt (es PP.1) (Vc D i) κ ∧ κ ∈ GfC (Vc D i) ∧
      finE (Vc D i) κ ∈ St (R.βV i) ∧ redFn (R.βV i) PP.1 (finE (Vc D i) κ) = (gm PP.1)⁻¹ ∧
      (∀ P', P' ≠ PP.1 → ¬ Lev.IsConjPl PP.1 P' → redFn (R.βV i) P' (finE (Vc D i) κ) = 1) ∧
      IsDetAt (es PP.1) (Vc D i) κ 1 := fun PP =>
    exists_local_lift_detOne hBV (hes PP.1 (Finset.mem_union_left _ PP.2)) (gm PP.1)⁻¹
      (by rw [map_inv, hgdet PP.1 PP.2, inv_one])
  choose κ h1 h2 h3 h4 h5 h6 using hκ
  have hnd : (Finset.univ : Finset ↥R.Pg).toList.Nodup := Finset.nodup_toList _
  have hmem : ∀ PP, PP ∈ (Finset.univ : Finset ↥R.Pg).toList := fun PP => Finset.mem_toList.2 (Finset.mem_univ _)
  have hlSt : ∀ g ∈ (Finset.univ : Finset ↥R.Pg).toList.map κ, finE (Vc D i) g ∈ St (R.βV i) := by
    intro g hg
    obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact h3 PP
  obtain ⟨hmSt, hmred⟩ := GlobalTheory.ParahoricLift.redFn_list_prod (Vc D i) (R.βV i) _ hlSt
  have hmG : ((Finset.univ : Finset ↥R.Pg).toList.map κ).prod ∈ GfC (Vc D i) :=
    (GfC (Vc D i)).list_prod_mem fun g hg => by
      obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
      exact h2 PP
  set m := ((Finset.univ : Finset ↥R.Pg).toList.map κ).prod with hm
  have hnc := GlobalTheory.SeeConjPlaces.pg_not_isConjPl R F hC.lev hC.grp
  have hredPg : ∀ PP ∈ R.Pg, redFn (R.βV i) PP (finE (Vc D i) m) = (gm PP)⁻¹ := by
    intro PP hPP
    rw [hmred PP, List.map_map, GlobalTheory.ParahoricLift.prod_map_single hnd (hmem ⟨PP, hPP⟩) _ fun PP' hne => ?_]
    · exact h4 ⟨PP, hPP⟩
    · exact h5 PP' PP (fun h => hne (Subtype.ext h.symm)) (hnc PP'.1 PP'.2 PP hPP)
  have hredQ : ∀ PP ∈ Q, redFn (R.βV i) PP (finE (Vc D i) m) = 1 := by
    intro PP hPP
    rw [hmred PP, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨PP', -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a1, a2⟩ := typePlace_off_twist R F hC hK.pl PP'.2 hPP
    exact h5 PP' PP a1 a2
  have hvfix : ω (m, 1) (R.vacP i) = R.vacP i := by
    refine om_vac_fix_prod _ fun g hg => ?_
    obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact om_vac_fix hW hSV hSW hFV hFW (hes PP.1 (Finset.mem_union_left _ PP.2)).1 (h1 PP) (h3 PP) (h6 PP)
      hvac.2.theta hvac.2.lat
  have hvfix' : ω (m⁻¹, 1) (R.vacP i) = R.vacP i := by
    conv_lhs => rw [← hvfix]
    rw [show ω (m⁻¹, 1) (ω (m, 1) (R.vacP i)) = (ω (m⁻¹, 1) * ω (m, 1)) (R.vacP i) from rfl, ← map_mul,
      Prod.mk_mul_mk, inv_mul_cancel, one_mul, Prod.mk_one_one, map_one]
    rfl
  have hmSt' : finE (Vc D i) m⁻¹ ∈ St (R.βV i) := by rw [map_inv]; exact inv_mem hmSt
  have hL := GlobalTheory.StabLatInv.mem_latO_iff_actO_mem D (Vc D i) (Wc D i) (R.ΛV i) (R.ΛW i) (R.βV i) (R.βW i) hSV hSW
    hFV hFW m⁻¹ 1 hmSt' (by rw [map_one]; exact one_mem _)
  have hos := (GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum hIS).conj
  have hth' := isThetaAt_move hW hSV hSW hos.idem hos.infPart_eq hL hvac.2.theta hvfix' hth
  have hΦ : (fun x => (fun x : WO (Vc D i) (Wc D i) => if IsHalf (cA D e) x ∧ IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) then omegaFree R i Q ξR (fun PP : Pl D.host.E => Matrix.of fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0) (fun PP => redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x)) else 0) (actO (Vc D i) (Wc D i) m⁻¹⁻¹ (1 : GA D (Wc D i))⁻¹ x)) = (fun x : WO (Vc D i) (Wc D i) => if IsHalf (cA D e) x ∧ IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) then omegaFree R i Q ξR y₀ (fun PP => redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x)) else 0) := by
    funext x
    rw [inv_inv, inv_one]
    exact datum_move R i Q ξR y₀ e hmSt hredQ (fun PP hPP => by rw [hredPg PP hPP, inv_inv]; exact hgmul PP hPP) x
  rw [hΦ] at hth'
  refine ⟨ω (m⁻¹, 1) φ₁, ⟨hvac, e, hIS, hth'⟩, m⁻¹, inv_mem hmG, 1, by rw [map_one, one_smul], isIntegral_one,
    by rw [inv_one]; exact isIntegral_one, one_ne_zero, fun h _ w hw => inCoefLat_mul R i (hC.lev.βV i) hmSt' h w hw⟩
end GlobalTheory.TypeMove
