-- Prove2me | solution 1 for GlobalTheory.PairTop.coef_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:21:32.906603+00:00
-- url     : https://prove2.me/submissions/13c6bd10-e012-409e-a1dc-ee641d456b6f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_83.hex_9b.Thm_GlobalTheory_PairTop_algZp_int
import Theorems.hex_80.hex_18.Thm_GlobalTheory_PairTop_cong_coeff_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_03.hex_3b.Thm_GlobalTheory_CuspDown_exists_restrict
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_DlEx_sp_mul
import Theorems.hex_a3.hex_1c.Thm_GlobalTheory_DlEx_sp_sub
import Theorems.hex_6e.hex_a0.Thm_GlobalTheory_DlEx_sp_theta
import Theorems.hex_43.hex_81.Thm_GlobalTheory_EdgeLoc_pint
import Theorems.hex_1c.hex_f5.Thm_GlobalTheory_Glue_DlUniq_key
import Theorems.hex_7b.hex_e6.Thm_GlobalTheory_Glue_EvRing_ev_ring
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_de.hex_33.Thm_GlobalTheory_Glue_Prim_mul
import Theorems.hex_5e.hex_b9.Thm_GlobalTheory_Glue_ev_cong_iff_and_unit
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_48.hex_0e.Thm_GlobalTheory_IoEx_exists_restrict
import Theorems.hex_27.hex_a5.Thm_GlobalTheory_IoEx_restrict_mul
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_0b.hex_26.Thm_GlobalTheory_KumDlog_IsDer_mono
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_95.hex_b5.Thm_GlobalTheory_QFam_QAllSubring_add
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_QFam_QAllSubring_mul
import Theorems.hex_a5.hex_d1.Thm_GlobalTheory_QFam_QConj_add
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_QFam_QConj_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_72.hex_17.Thm_GlobalTheory_SiegTwo_Form_mono
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_primCan
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
namespace GlobalTheory.PairTop
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω)
    (hpA : ((p : ℕ) : Ω) ∈ A.nonunits) (hclo : IsClo p Ωl) (T : GlobalTheory.K5.Tower p Ωl) (j : Ω →+* Ωl)
    (hint : ∀ x, x ∈ A ↔ IsInt p (j x)) (L n K0 : ℕ) (ψ : O0 p →+* Ωl) (hψ : IsReb T L ψ)
    (PA PB φ : HahnSeries ℚ Ω) (hPA : Prim A PA) (hPB : Prim A PB)
    (sA : GlobalTheory.DlEx.Sp (p ^ L) PA) (sB : GlobalTheory.DlEx.Sp (p ^ L) PB) (sφ : GlobalTheory.DlEx.Sp (p ^ L) φ) (hφA : ∀ r, φ.coeff r ∈ A)
    (hφ : ∀ r, CgA A p n ((φ * PA * PB).coeff r)
      ((theta ((p ^ L : ℕ) : ℚ) PA * PB - PA * theta ((p ^ L : ℕ) : ℚ) PB).coeff r))
    (a a' b b' : Ωl) (hEa : Ev ψ (fun m : ℤ => j (PA.coeff ((m : ℚ) / (p : ℚ) ^ L))) a a')
    (hEb : Ev ψ (fun m : ℤ => j (PB.coeff ((m : ℚ) / (p : ℚ) ^ L))) b b') (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (D : ℚ → Ω) (m0 : ℤ) (hDA : ∀ r, D r ∈ A) (hDs : ∀ r, D r ≠ 0 → ∃ m : ℤ, m0 ≤ m ∧ r = (m : ℚ) / (p : ℚ) ^ L)
    (DL : HahnSeries ℤ Ωl) (dv dv' : Ωl) (hED : Ev ψ DL.coeff dv dv')
    (hDc : ∀ m : ℤ, Cong p n (DL.coeff m) (j (D ((m : ℚ) / (p : ℚ) ^ L))))
    (hv : Cong p n ((p : Ωl) ^ K0 * (a' / a - b' / b)) dv) (r : ℚ) :
    CgA A p n ((p : Ω) ^ K0 * φ.coeff r) (D r) := by
  haveI : CharZero Ω := algebraRat.charZero Ω
  have hM : 0 < p ^ L := pow_pos hp.out.pos L
  have cM : ((p ^ L : ℕ) : ℚ) = (p : ℚ) ^ L := by push_cast; rfl
  have hp0 : (0 : ℚ) < (p : ℚ) ^ L := cM ▸ (by exact_mod_cast hM)
  have R := EvRing.ev_ring p Ωl hclo T L ψ hψ
  obtain ⟨ia, -, ⟨CA, hCA⟩, ⟨a'', hTA⟩, -⟩ := R.2 _ _ _ hEa
  obtain ⟨ib, -, ⟨CB, hCB⟩, ⟨b'', hTB⟩, -⟩ := R.2 _ _ _ hEb
  obtain ⟨TA, hTA'⟩ := (R.2 _ _ _ hTA).2.2.1
  obtain ⟨TB, hTB'⟩ := (R.2 _ _ _ hTB).2.2.1
  rw [← hCA] at hEa
  rw [← hCB] at hEb
  rw [← hTA'] at hTA
  rw [← hTB'] at hTB
  have hU := (R.1 _ _ _ _ _ _ (R.1 _ _ _ _ _ _ hTA hEb).1 (R.1 _ _ _ _ _ _ hEa hTB).1).2.2
  have hU2 := (R.2 _ _ _ hU).2.2.2.2.1 (((p : ℤ) ^ K0 : ℤ) : Ωl) (Basic.isInt_intCast _) (algZp_int _)
  obtain ⟨U2, hU2'⟩ := (R.2 _ _ _ hU2).2.2.1
  rw [← hU2'] at hU2
  have hW := (R.1 _ _ _ _ _ _ hU2 (R.1 _ _ _ _ _ _ hED (R.1 _ _ _ _ _ _ hEa hEb).1).1).2.2
  have hW0 := (ev_cong_iff_and_unit p Ωl hclo T L ψ hψ n _ _ _ hW).1.1 (by
    obtain ⟨z, hz, e⟩ := hv
    refine ⟨z * (a * b), IsIntegral.mul hz (IsIntegral.mul ia ib), ?_⟩
    have e2 : a' * b - a * b' = (a' / a - b' / b) * (a * b) := by field_simp
    rw [e2]
    push_cast
    linear_combination (a * b) * e)
  let Dh : HahnSeries ℚ Ω := ⟨D, by
    have h1 : (Set.Ici m0).IsPWO := Set.IsWF.isPWO (BddBelow.wellFoundedOn_lt bddBelow_Ici)
    refine (h1.image_of_monotone (f := fun m : ℤ => (m : ℚ) / (p : ℚ) ^ L) (fun x y hxy => ?_)).mono (fun q hq => ?_)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hxy) hp0.le
    · obtain ⟨m, hm, rfl⟩ := hDs q hq
      exact ⟨m, hm, rfl⟩⟩
  have sD : GlobalTheory.DlEx.Sp (p ^ L) Dh := by
    intro q hq
    obtain ⟨m, -, rfl⟩ := hDs q hq
    rw [cM, div_mul_cancel₀ _ hp0.ne']
    simp
  have sP := GlobalTheory.DlEx.sp_mul sA sB
  have sE : GlobalTheory.DlEx.Sp (p ^ L) ((p : Ω) ^ K0 • φ - Dh) :=
    GlobalTheory.DlEx.sp_sub (fun q hq => sφ q (fun h0 => hq (by simp [h0]))) sD
  have hP : Prim A (PA * PB) := Prim.mul A _ _ hPA hPB
  have cA : ∀ m : ℤ, CA.coeff m = j (PA.coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) := fun m => by rw [hCA, cM]
  have cB : ∀ m : ℤ, CB.coeff m = j (PB.coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) := fun m => by rw [hCB, cM]
  have cT : ∀ (P : HahnSeries ℚ Ω) (m : ℤ), j ((theta ((p ^ L : ℕ) : ℚ) P).coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) =
      (m : Ωl) * j (P.coeff ((m : ℚ) / (p : ℚ) ^ L)) := fun P m => by
    show j (algebraMap ℚ Ω (((p ^ L : ℕ) : ℚ) * ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) * P.coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) = _
    rw [cM, mul_div_cancel₀ _ hp0.ne', map_intCast, map_mul, map_intCast]
  have cTA : ∀ m : ℤ, TA.coeff m = j ((theta ((p ^ L : ℕ) : ℚ) PA).coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) :=
    fun m => by rw [hTA', cT]
  have cTB : ∀ m : ℤ, TB.coeff m = j ((theta ((p ^ L : ℕ) : ℚ) PB).coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) :=
    fun m => by rw [hTB', cT]
  have cP := GlobalTheory.IoEx.restrict_mul j hM PA PB CA CB sA sB cA cB
  obtain ⟨D0, hD0⟩ := GlobalTheory.IoEx.exists_restrict hM Dh
  have cD : ∀ m : ℤ, (D0.map j).coeff m = j (Dh.coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ))) := fun m => by
    rw [HahnSeries.map_coeff, hD0]
  have key := GlobalTheory.primCan p A hpA n (p ^ L) (PA * PB) ((p : Ω) ^ K0 • φ - Dh) hM hP sP (fun q => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      exact sub_mem (mul_mem (pow_mem (natCast_mem A p) _) (hφA q)) (hDA q)) (fun q => by
    by_cases hq : (q * ((p ^ L : ℕ) : ℚ)).den = 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = (m : ℚ) / ((p ^ L : ℕ) : ℚ) :=
        ⟨(q * ((p ^ L : ℕ) : ℚ)).num, by rw [(Rat.den_eq_one_iff _).1 hq, mul_div_cancel_right₀ _ (cM ▸ hp0.ne')]⟩
      obtain ⟨z, hz, ez⟩ := hφ ((m : ℚ) / ((p ^ L : ℕ) : ℚ))
      obtain ⟨w, hw, ew⟩ := hW0 m
      obtain ⟨y, hy, ey⟩ := cong_coeff_mul (p := p) (n := n) (U := DL - D0.map j) (V := CA * CB) (fun i => by
        obtain ⟨y, hy, ey⟩ := hDc i
        refine ⟨y, hy, ?_⟩
        rw [HahnSeries.coeff_sub, cD, cM, sub_zero]
        exact ey) (fun i => by rw [cP]; exact (hint _).1 (hP.1 _)) m
      rw [sub_mul, HahnSeries.coeff_sub, GlobalTheory.IoEx.restrict_mul j hM Dh (PA * PB) _ _ sD sP cD cP] at ey
      rw [HahnSeries.coeff_sub, hU2'] at ew
      dsimp only at ew
      rw [HahnSeries.coeff_sub, GlobalTheory.IoEx.restrict_mul j hM _ PB _ _ (GlobalTheory.DlEx.sp_theta _ sA) sB cTA cB,
        GlobalTheory.IoEx.restrict_mul j hM PA _ _ _ sA (GlobalTheory.DlEx.sp_theta _ sB) cA cTB] at ew
      rw [HahnSeries.coeff_sub] at ez
      have ez' := congrArg j ez
      have e0 : ((p : Ω) ^ K0 • φ - Dh) * (PA * PB) = (p : Ω) ^ K0 • (φ * PA * PB) - Dh * (PA * PB) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]; ring
      rw [e0, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      have hpn : (p : Ω) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      have hpn' : (p : Ωl) ^ n ≠ 0 := by
        have := (map_ne_zero j).2 hpn
        rwa [map_pow, map_natCast] at this
      generalize (φ * PA * PB).coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ)) = X1 at ez' ⊢
      generalize (Dh * (PA * PB)).coeff ((m : ℚ) / ((p ^ L : ℕ) : ℚ)) = X2 at ey ⊢
      refine ⟨((p : Ω) ^ K0 * X1 - X2) / (p : Ω) ^ n, (hint _).2 ?_, by field_simp; ring⟩
      have e5 : j (((p : Ω) ^ K0 * X1 - X2) / (p : Ω) ^ n) = (p : Ωl) ^ K0 * j z + w + y := by
        simp only [map_div₀, map_sub, map_mul, map_pow, map_natCast] at ez' ⊢
        rw [div_eq_iff hpn']
        rw [Int.cast_pow, Int.cast_natCast] at ew
        linear_combination (p : Ωl) ^ K0 * ez' + ew + ey
      rw [e5]
      exact ((IsIntegral.mul (GlobalTheory.EdgeLoc.pint K0) ((hint z).1 hz)).add hw).add hy
    · have : (((p : Ω) ^ K0 • φ - Dh) * (PA * PB)).coeff q = 0 := by
        by_contra h0
        exact hq (GlobalTheory.DlEx.sp_mul sE sP q h0)
      rw [this]
      exact ⟨0, zero_mem A, by simp⟩) r
  obtain ⟨z, hz, ez⟩ := key
  refine ⟨z, hz, ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul, sub_zero] at ez
  exact ez
end GlobalTheory.PairTop
