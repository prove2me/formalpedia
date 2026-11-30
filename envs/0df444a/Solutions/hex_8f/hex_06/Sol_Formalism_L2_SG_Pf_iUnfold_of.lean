-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iUnfold_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:34:20.334729+00:00
-- url     : https://prove2.me/submissions/85186c70-2afb-4dee-97c1-d293d4287754

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_43.hex_2f.Thm_Formalism_L2_SG_Pf_mult_left
import Theorems.hex_e6.hex_1b.Thm_Formalism_L2_SG_Pf_normI_nonneg
import Theorems.hex_cd.hex_1a.Thm_Formalism_L2_SG_Pf_exponentN1_nonneg
import Theorems.hex_81.hex_f1.Thm_Formalism_L2_SG_Pf_n_pos
import Theorems.hex_5f.hex_bf.Thm_Formalism_L2_SG_Pf_one_mem_sinf
import Theorems.hex_af.hex_18.Thm_Formalism_L2_SG_Pf_sinf_mul
import Theorems.hex_5d.hex_71.Thm_Formalism_L2_SG_Pf_sinf_inv
import Theorems.hex_3a.hex_60.Thm_Formalism_L2_SG_Pf_sfin_mul
import Theorems.hex_d0.hex_2e.Thm_Formalism_L2_SG_Pf_srat_mem
import Theorems.hex_db.hex_b7.Thm_Formalism_L2_SG_Pf_nfin_sfin
import Theorems.hex_de.hex_2c.Thm_Formalism_L2_SG_Pf_hfin_sfin
import Theorems.hex_11.hex_b0.Thm_Formalism_L2_SG_Pf_setLIntegral_le_of_cover
import Theorems.hex_85.hex_83.Thm_Formalism_L2_SG_Pf_wt_left
import Theorems.hex_c3.hex_f3.Thm_Formalism_L2_SG_Pf_wt_meas
import Theorems.hex_bb.hex_86.Thm_Formalism_L2_SG_Pf_wt_int
import Theorems.hex_14.hex_77.Thm_Formalism_L2_SG_Pf_weil_bound
import Theorems.hex_67.hex_c3.Thm_Formalism_L2_SG_Pf_prod_bound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_46.hex_01.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq
import Theorems.hex_c0.hex_72.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq_zero
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter)
    (hSG : SGroup X u) (hSC : SCompact X u) (hKT : LevelSubgroupCompactOpen X) (hPU : PsiUnit X u) (hCB : ColBound X u hK)
    (hWI : WuNormInv X u) (hWM : WeightMeas X u) (hSec : SinfSection X u) (hNG : NormGeOne X.B.I) :
    Cut.IUnfold X u hK := by
  intro hMP hWD hPW T Ω hΩ Fs hFs
  have hn := n_pos X
  obtain ⟨CS, hCS, hdec⟩ := hSC

  obtain ⟨CC, hCCd⟩ : ∃ CC : Set X.B.I.GA,
      CC = (fun p : X.B.I.GA × X.B.I.Gf => p.1 * ((1, X.xu u * p.2) : X.B.I.GA)) '' (CS ×ˢ X.K2) := ⟨_, rfl⟩
  have hCC : IsCompact CC := hCCd ▸ (hCS.prod hKT.2).image (by fun_prop)
  obtain ⟨C, hC⟩ := hMP Ω CC hΩ hCC
  obtain ⟨M, hM⟩ := hCB T
  obtain ⟨N1, hN1d⟩ : ∃ N1 : ℝ, N1 = WuDecay.N1 X := ⟨_, rfl⟩
  have hN1 : 0 ≤ N1 := hN1d ▸ exponentN1_nonneg X.B.I

  obtain ⟨a, B, ha, ha1, hB, hBint, hsec⟩ := hSec (Prod.fst '' CS) (hCS.image continuous_fst)

  obtain ⟨Cf, hCfd⟩ : ∃ Cf : Set X.B.I.Gf,
      Cf = (fun p : X.B.I.GA × X.B.I.Gf => p.1.2 * X.xu u * p.2) '' (CS ×ˢ X.K2) := ⟨_, rfl⟩
  have hCfc : IsCompact Cf := hCfd ▸ (hCS.prod hKT.2).image (by fun_prop)
  have hCfo : IsOpen Cf := by
    have e : Cf = ⋃ c ∈ CS, (fun z => (c.2 * X.xu u)⁻¹ * z) ⁻¹' X.K2 := by
      rw [hCfd]
      ext z
      constructor
      · rintro ⟨⟨c, k⟩, ⟨hc, hk⟩, rfl⟩
        refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
        show (c.2 * X.xu u)⁻¹ * (c.2 * X.xu u * k) ∈ X.K2
        rwa [← mul_assoc, inv_mul_cancel, one_mul]
      · intro hz
        obtain ⟨c, hc, hk⟩ := Set.mem_iUnion₂.1 hz
        refine ⟨(c, (c.2 * X.xu u)⁻¹ * z), ⟨hc, hk⟩, ?_⟩
        show c.2 * X.xu u * ((c.2 * X.xu u)⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact isOpen_biUnion fun c _ => hKT.1.preimage (continuous_const_mul _)
  have hμf : X.B.μf Cf < ⊤ := hCfc.measure_lt_top

  obtain ⟨K0, hK0d⟩ : ∃ K0 : ℝ≥0∞, K0 = ENNReal.ofReal (max C 0 * 2 ^ N1 * max M 0) := ⟨_, rfl⟩
  have hΨm : Measurable fun y : X.B.I.GA => K0 * (wt X u y.1 * a y.1) * Cf.indicator 1 y.2 :=
    Measurable.mul (Measurable.const_mul (((wt_meas X u hWM).mul ha).comp measurable_fst) _)
      ((measurable_one.indicator hCfo.measurableSet).comp measurable_snd)

  have hA : ∀ y : X.B.I.GA, FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω y * ‖Ph X u hK T y‖ₑ ≤
      ∑' γ : Srat X u, K0 * (wt X u ((γ : X.B.I.GA) * y).1 * a ((γ : X.B.I.GA) * y).1) *
        Cf.indicator 1 ((γ : X.B.I.GA) * y).2 := by
    intro y
    by_cases hex : ∃ n h k, IsDec X u y.2 n h k
    swap
    · rw [Cut.ph_eq_zero X u hK T y hex]; simp
    obtain ⟨n, h, k, hnN, hkK, hy2⟩ := hex
    have hsf : n * (h : X.B.I.Gf) ∈ SfinU X u := sfin_mul X u hSG (nfin_sfin X u hnN) (hfin_sfin X u h)
    have hdecomp : ∀ (t : X.B.I.Ginf) (σ c : X.B.I.GA), σ * c = ((t⁻¹, n * (h : X.B.I.Gf)) : X.B.I.GA) →
        y = σ * (c * ((1, X.xu u * k) : X.B.I.GA) * ((t * y.1, 1) : X.B.I.GA)) := by
      intro t σ c hσc
      rw [← mul_assoc, ← mul_assoc, hσc]
      refine Prod.ext ?_ ?_
      · show y.1 = t⁻¹ * 1 * (t * y.1)
        rw [mul_one, inv_mul_cancel_left]
      · show y.2 = n * (h : X.B.I.Gf) * (X.xu u * k) * 1
        rw [hy2, mul_one, mul_assoc (n * (h : X.B.I.Gf))]

    have hPh : ‖Ph X u hK T y‖ ≤ max M 0 * ‖X.Wu u y.1‖ := by
      rw [Cut.ph_eq X u hK hPW T y n h k ⟨hnN, hkK, hy2⟩]
      unfold phVal
      rw [norm_mul, norm_mul, hK.2.2.2.2 k hkK, mul_one]
      calc ‖X.psiFinU u n‖ * ‖(T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.Wu u y.1) (1, h)‖
          ≤ 1 * (M * ‖X.Wu u y.1‖) := mul_le_mul (hPU n hnN) (hM h _) (norm_nonneg _) zero_le_one
        _ ≤ max M 0 * ‖X.Wu u y.1‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

    obtain ⟨ν0, hν0⟩ : ∃ ν0 : ℝ, ν0 = WuDecay.nuInf X u y.1 := ⟨_, rfl⟩
    haveI : Nonempty (X.SinfU u) := ⟨⟨1, one_mem_sinf X u⟩⟩
    have hν1 : 1 ≤ ν0 := hν0 ▸ le_ciInf fun t => hNG hn _
    obtain ⟨t, ht⟩ : ∃ t : X.SinfU u, WuDecay.normInf X ((t : X.B.I.Ginf) * y.1) < ν0 + 1 :=
      exists_lt_of_ciInf_lt (by
        have h' : WuDecay.nuInf X u y.1 < ν0 + 1 := by rw [← hν0]; linarith
        exact h')
    obtain ⟨σ, hσ, c, hc, hdc⟩ := hdec (((t : X.B.I.Ginf)⁻¹, n * (h : X.B.I.Gf)) : X.B.I.GA)
      (sinf_inv X u hSG t.2) hsf
    have hmy : FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω y ≤
        ENNReal.ofReal (max C 0 * 2 ^ N1 * ν0 ^ N1) := by
      rw [hdecomp t σ c hdc.symm, mult_left _ Ω σ (Subgroup.mem_inf.1 hσ).1]
      have hcc : c * ((1, X.xu u * k) : X.B.I.GA) ∈ CC := hCCd ▸ ⟨(c, k), ⟨hc, hkK⟩, rfl⟩
      refine (hC _ hcc _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hN1d]
      have h0 : 0 ≤ WuDecay.normInf X ((t : X.B.I.Ginf) * y.1) := normI_nonneg _ _
      have h1 : WuDecay.normInf X ((t : X.B.I.Ginf) * y.1) ^ N1 ≤ (2 * ν0) ^ N1 :=
        Real.rpow_le_rpow h0 (by linarith) hN1
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      calc C * WuDecay.normInf X ((t : X.B.I.Ginf) * y.1) ^ N1
          ≤ max C 0 * WuDecay.normInf X ((t : X.B.I.Ginf) * y.1) ^ N1 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h0 _)
        _ ≤ max C 0 * (2 ^ N1 * ν0 ^ N1) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
        _ = max C 0 * 2 ^ N1 * ν0 ^ N1 := by ring
    have hmain : FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω y * ‖Ph X u hK T y‖ₑ ≤ K0 * wt X u y.1 := by
      have hPe : ‖Ph X u hK T y‖ₑ ≤ ENNReal.ofReal (max M 0) * ‖X.Wu u y.1‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal hPh
      have hC2 : 0 ≤ max C 0 * 2 ^ N1 := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
      calc FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω y * ‖Ph X u hK T y‖ₑ
          ≤ ENNReal.ofReal (max C 0 * 2 ^ N1 * ν0 ^ N1) * (ENNReal.ofReal (max M 0) * ‖X.Wu u y.1‖ₑ) :=
            mul_le_mul' hmy hPe
        _ = K0 * wt X u y.1 := by
            rw [hK0d, wt, ← hN1d, ← hν0, ENNReal.ofReal_mul hC2, ENNReal.ofReal_mul hC2]
            ring

    obtain ⟨t', ht', hat⟩ := hsec y.1
    obtain ⟨σ', hσ', c', hc', hdc'⟩ := hdec ((t'⁻¹, n * (h : X.B.I.Gf)) : X.B.I.GA) (sinf_inv X u hSG ht') hsf
    have hc'1 : c'.1 ∈ X.SinfU u := by
      have e1 : c' = σ'⁻¹ * ((t'⁻¹, n * (h : X.B.I.Gf)) : X.B.I.GA) := by
        rw [hdc', ← mul_assoc, inv_mul_cancel, one_mul]
      rw [e1]
      exact sinf_mul X u hSG (sinf_inv X u hSG (srat_mem X u hSG hσ').1) (sinf_inv X u hSG ht')
    have hz : σ'⁻¹ * y = c' * ((1, X.xu u * k) : X.B.I.GA) * ((t' * y.1, 1) : X.B.I.GA) := by
      have e := hdecomp t' σ' c' hdc'.symm
      calc σ'⁻¹ * y = σ'⁻¹ * (σ' * (c' * ((1, X.xu u * k) : X.B.I.GA) * ((t' * y.1, 1) : X.B.I.GA))) := by
            rw [← e]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hS1 : c'.1 * t' ∈ X.SinfU u := sinf_mul X u hSG hc'1 ht'
    have hz1 : (σ'⁻¹ * y).1 = c'.1 * t' * y.1 := by
      rw [hz]; show c'.1 * 1 * (t' * y.1) = c'.1 * t' * y.1; rw [mul_one, mul_assoc]
    have hz2 : (σ'⁻¹ * y).2 ∈ Cf := by
      rw [hz, hCfd]
      refine ⟨(c', k), ⟨hc', hkK⟩, ?_⟩
      show c'.2 * X.xu u * k = c'.2 * (X.xu u * k) * 1
      rw [mul_one, mul_assoc]
    have hterm : K0 * (wt X u (σ'⁻¹ * y).1 * a (σ'⁻¹ * y).1) * Cf.indicator 1 (σ'⁻¹ * y).2 = K0 * wt X u y.1 := by
      rw [hz1, wt_left X u hSG hWI hS1, hat c'.1 ⟨c', hc', rfl⟩ hc'1, Set.indicator_of_mem hz2, mul_one,
        Pi.one_apply, mul_one]
    calc FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω y * ‖Ph X u hK T y‖ₑ ≤ K0 * wt X u y.1 := hmain
      _ = K0 * (wt X u (σ'⁻¹ * y).1 * a (σ'⁻¹ * y).1) * Cf.indicator 1 (σ'⁻¹ * y).2 := hterm.symm
      _ ≤ ∑' γ : Srat X u, K0 * (wt X u ((γ : X.B.I.GA) * y).1 * a ((γ : X.B.I.GA) * y).1) *
            Cf.indicator 1 ((γ : X.B.I.GA) * y).2 :=
          ENNReal.le_tsum (f := fun γ : Srat X u => K0 * (wt X u ((γ : X.B.I.GA) * y).1 *
            a ((γ : X.B.I.GA) * y).1) * Cf.indicator 1 ((γ : X.B.I.GA) * y).2)
            ⟨σ'⁻¹, (Srat X u).inv_mem hσ'⟩

  haveI : (X.B.I.muA X.B.μf).IsMulLeftInvariant := (Cut.muA_isHaar' X.B.I X.B.μf).toIsMulLeftInvariant
  haveI : Countable (Srat X u) := by
    have h1 : ((Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I : Subgroup X.B.I.GA) : Set X.B.I.GA).Countable :=
      Set.countable_coe_iff.1 (Formalism.MainNotions.LeviCoordinates.rr_GF_countable X.B.I)
    exact (h1.mono fun x hx => (Subgroup.mem_inf.1 hx).1).to_subtype
  unfold PoincareSeriesSquareIntegrable.multiplicityLIntegral
  refine lt_of_le_of_lt (setLIntegral_le_of_cover (Srat X u) hFs _ _ hΨm hA) ?_
  have hK0 : K0 ≠ ⊤ := hK0d ▸ ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt (prod_bound X u K0 hK0 a ha1 Cf hμf.ne) ?_
  refine lt_of_le_of_lt (mul_le_mul' (mul_le_mul' le_rfl
    (weil_bound X u hSG hWI hWM a ha B hB.ne hBint)) le_rfl) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hK0.lt_top (ENNReal.mul_lt_top (wt_int X u hWD) hB)) hμf
end Formalism.L2.SG.Pf
