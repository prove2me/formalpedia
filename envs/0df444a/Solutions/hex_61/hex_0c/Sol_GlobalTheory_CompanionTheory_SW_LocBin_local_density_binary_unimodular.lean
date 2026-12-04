-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.LocBin.local_density_binary_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:15.470011+00:00
-- url     : https://prove2.me/submissions/07542482-a40b-4c9f-8070-29f4bbfc61d9

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
import Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
import Theorems.hex_60.hex_6f.Thm_GlobalTheory_CompanionTheory_SW_LocBin_bound_step_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_0a.Thm_GlobalTheory_CompanionTheory_SW_GBall_div_int
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_exists_unif
import Theorems.hex_9d.hex_bf.Thm_GlobalTheory_CompanionTheory_SW_GBall_lam_scale
import Theorems.hex_7e.hex_bd.Thm_GlobalTheory_CompanionTheory_SW_GBall_meas_prim
import Theorems.hex_54.hex_29.Thm_GlobalTheory_CompanionTheory_SW_GBall_mem_int
import Theorems.hex_42.hex_bd.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_mul_lt
import Theorems.hex_92.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_ne_zero
import Theorems.hex_64.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_scale
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_nonprim
import Theorems.hex_99.hex_57.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_smul
import Theorems.hex_56.hex_41.Thm_GlobalTheory_CompanionTheory_SW_GBall_val_inv
import Theorems.hex_69.hex_06.Thm_GlobalTheory_CompanionTheory_SW_GBall_val_pp
import Theorems.hex_12.hex_8c.Thm_GlobalTheory_CompanionTheory_SW_Hensel_mem_int
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_succ
import Theorems.hex_5b.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_zero
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_succ
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_zero
import Theorems.hex_ad.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_succ
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_zero
import Theorems.hex_08.hex_63.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_succ
import Theorems.hex_df.hex_cb.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_LocalDensityCompare_q_smul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_T_local_quadratic_density_near_one
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_zero
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LocBin
open GlobalTheory.CompanionTheory.SW.GBall
namespace GlobalTheory.CompanionTheory.SW.LocBin
theorem _root_.solution {ι : Type} [Fintype ι] {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {lam : Measure (Fv F v)} (hstd : IsStdV v lam)
    (h2 : Valued.v (2 : Fv F v) = 1)
    [DecidableEq ι] (B : Matrix ι ι (Fv F v)) (hsym : B.IsSymm)
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v B.det = 1)
    (hc : Fintype.card ι = 2 * 2) (n : ℕ) :
    ∀ s : Fv F v, s ∈ v.adicCompletionIntegers F → s ≠ 0 → WithZero.exp (-(n : ℤ)) ≤ Valued.v s →
      ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 3 / (Ideal.absNorm v.asIdeal : ℝ) ∧
        ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
          (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
            (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hs0 hn
  obtain ⟨Dp, hDp, hprim⟩ := GlobalTheory.T.local_quadratic_density_near_one F v lam hstd h2 ι B hsym hB hdet 2 hc (by omega) s hs
  obtain ⟨π, hπ⟩ := exists_unif v
  have hπ0 := pi_ne_zero hπ
  have hs1 : Valued.v s ≤ 1 := mem_int.1 hs
  have hball : ∀ A : Set (Fv F v), A ⊆ {z | Valued.v (z - s) < Valued.v s} →
      A ⊆ {z | Valued.v (z - s) < 1} := fun A h z hz => lt_of_lt_of_le (h hz) hs1
  have hqN : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hqN
  by_cases hcase : WithZero.exp (-2 : ℤ) < Valued.v s
  · refine ⟨Dp, ?_, fun A hA hsub => ?_⟩
    · refine hDp.trans ?_
      have hq0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
      have h3 : 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * 2 - 1) ≤
          1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
      have h4 : 3 / (Ideal.absNorm v.asIdeal : ℝ) =
          1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - 1) + 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - 1) +
            1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - 1) := by
        norm_num
        ring
      have h5 : 0 ≤ 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - 1) := by positivity
      rw [h4]
      linarith
    · rw [← hprim A hA (hball A hsub)]
      congr 1
      ext x
      constructor
      · rintro ⟨hx, hQ⟩
        refine ⟨hx, ?_, hQ⟩
        by_contra hnp
        have h5 := q_nonprim h2 hB hπ hx hnp
        have hlt : Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) - s) < Valued.v s := hsub hQ
        have hv := Valuation.map_eq_of_sub_lt Valued.v hlt
        rw [hv] at h5
        exact absurd h5 (not_le.2 hcase)
      · rintro ⟨hx, -, hQ⟩
        exact ⟨hx, hQ⟩
  · have hcase' : Valued.v s ≤ WithZero.exp (-2 : ℤ) := not_lt.1 hcase
    obtain ⟨s', hs'⟩ : ∃ s', s' = π⁻¹ * (π⁻¹ * s) := ⟨_, rfl⟩
    have hss : π * (π * s') = s := by
      rw [hs', mul_inv_cancel_left₀ hπ0, mul_inv_cancel_left₀ hπ0]
    have hvs' : Valued.v s' = WithZero.exp (2 : ℤ) * Valued.v s := by
      rw [hs', map_mul, map_mul, val_inv hπ, ← mul_assoc, ← WithZero.exp_add]
      norm_num
    have hvs : Valued.v s = WithZero.exp (-2 : ℤ) * Valued.v s' := by
      rw [← val_pp hπ, hss]
    have hs'1 : Valued.v s' ≤ 1 := by
      rw [hvs']
      calc WithZero.exp (2 : ℤ) * Valued.v s ≤ WithZero.exp (2 : ℤ) * WithZero.exp (-2 : ℤ) :=
            mul_le_mul' le_rfl hcase'
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hs'0 : s' ≠ 0 := by
      intro h
      rw [h] at hss
      simp at hss
      exact hs0 hss.symm
    have hn2 : 2 ≤ n := by
      have h6 := WithZero.exp_le_exp.1 (hn.trans hcase')
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : WithZero.exp (-(m : ℤ)) ≤ Valued.v s' := by
      rw [hvs']
      calc WithZero.exp (-(m : ℤ)) = WithZero.exp (2 : ℤ) * WithZero.exp (-((m + 2 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add]
            congr 1
            push_cast
            ring
        _ ≤ _ := mul_le_mul' le_rfl hn
    obtain ⟨D', hD', hdens⟩ := ih m (by omega) s' (mem_int.2 hs'1) hs'0 hm
    obtain ⟨q, hqq⟩ : ∃ q : ℝ≥0, q = (Ideal.absNorm v.asIdeal : ℝ≥0) := ⟨_, rfl⟩
    have hqR : (q : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by rw [hqq]; simp
    have hqE : (q : ℝ≥0∞) = (Ideal.absNorm v.asIdeal : ℝ≥0∞) := by rw [hqq]; simp
    have hq0 : q ≠ 0 := by
      intro h
      rw [h] at hqR
      rw [← hqR] at hq
      norm_num at hq
    refine ⟨Dp + q ^ 2 / q ^ (2 * 2) * D', ?_, fun A hA hsub => ?_⟩
    · have h7 := bound_step_two hq hD' hDp
      rw [← hqR] at h7 ⊢
      push_cast
      exact h7
    · obtain ⟨T, hT⟩ : ∃ T : Set (ι → Fv F v), T = {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} := ⟨_, rfl⟩
      rw [← hT]
      have hsplit := measure_inter_add_sdiff (μ := Measure.pi fun _ : ι => lam) T
        (meas_prim (ι := ι) (v := v))
      have hTP : T ∩ {x : ι → Fv F v | ∃ i, Valued.v (x i) = 1} =
          {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (∃ i, Valued.v (x i) = 1) ∧
            (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} := by
        rw [hT]
        ext x
        constructor
        · rintro ⟨⟨a, b⟩, c⟩
          exact ⟨a, c, b⟩
        · rintro ⟨a, c, b⟩
          exact ⟨⟨a, b⟩, c⟩
      rw [hTP, hprim A hA (hball A hsub)] at hsplit
      obtain ⟨hAm, hAl⟩ := lam_scale hstd hπ hA
      have hsub' : {z | π * (π * z) ∈ A} ⊆ {z | Valued.v (z - s') < Valued.v s'} := by
        intro z hz
        have h8 : Valued.v (π * (π * z) - s) < Valued.v s := hsub hz
        have h9 : π * (π * z) - s = π * (π * (z - s')) := by
          rw [← hss]; ring
        rw [h9, val_pp hπ, hvs] at h8
        by_contra h10
        exact absurd (mul_le_mul' (le_refl (WithZero.exp (-2 : ℤ))) (not_lt.1 h10)) (not_le.2 h8)
      have hS := hdens _ hAm hsub'
      have hpre : {y : ι → Fv F v | (fun i => π * y i) ∈ T \ {x | ∃ i, Valued.v (x i) = 1}} =
          {y | (∀ i, y i ∈ v.adicCompletionIntegers F) ∧
            (2 : Fv F v)⁻¹ * (y ⬝ᵥ (B *ᵥ y)) ∈ {z | π * (π * z) ∈ A}} := by
        rw [hT]
        ext y
        constructor
        · rintro ⟨⟨hx, hQ⟩, hnp⟩
          refine ⟨fun i => ?_, ?_⟩
          · have h11 := div_int hπ (mem_int.1 (hx i)) fun h => hnp ⟨i, h⟩
            rw [inv_mul_cancel_left₀ hπ0] at h11
            exact mem_int.2 h11
          · change π * (π * _) ∈ A
            rw [← q_smul]
            exact hQ
        · rintro ⟨hy, hQ⟩
          refine ⟨⟨fun i => mem_int.2 (pi_mul_lt hπ (mem_int.1 (hy i))).le, ?_⟩, ?_⟩
          · rw [q_smul]
            exact hQ
          · rintro ⟨i, hi⟩
            exact absurd hi (pi_mul_lt hπ (mem_int.1 (hy i))).ne
      have hscale := pi_scale hstd hπ (ι := ι) (T \ {x | ∃ i, Valued.v (x i) = 1})
      rw [hpre, hS, hAl, hc, ← hqE] at hscale
      have hne : (q : ℝ≥0∞) ^ (2 * 2) ≠ 0 := pow_ne_zero _ (by simpa using hq0)
      have htop : (q : ℝ≥0∞) ^ (2 * 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
      have hX : (Measure.pi fun _ : ι => lam) (T \ {x | ∃ i, Valued.v (x i) = 1}) =
          ((q : ℝ≥0∞) ^ (2 * 2))⁻¹ * ((D' : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2 * lam A)) := by
        rw [hscale, ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]
      rw [← hsplit, hX]
      have hq2 : q ^ (2 * 2) ≠ 0 := pow_ne_zero _ hq0
      push_cast [ENNReal.coe_div hq2]
      rw [div_eq_mul_inv]
      ring
end GlobalTheory.CompanionTheory.SW.LocBin
