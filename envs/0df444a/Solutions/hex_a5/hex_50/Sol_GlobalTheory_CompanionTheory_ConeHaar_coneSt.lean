-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.coneSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:47:40.444275+00:00
-- url     : https://prove2.me/submissions/52209bfd-fe78-4ecd-839c-5b90621f53b2

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_31.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpenStatement
import Definitions.hex_87.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactorStatement
import Definitions.hex_64.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminantStatement
import Definitions.hex_8a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureCongruenceInvariantStatement
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFiniteStatement
import Definitions.hex_25.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureDensityFormulaStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegrationStatement
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_open
import Theorems.hex_17.hex_28.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_chol
import Theorems.hex_e0.hex_ea.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_lin
import Theorems.hex_7f.hex_03.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_meas
import Theorems.hex_19.hex_21.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_fin
import Theorems.hex_5d.hex_a7.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_ne
import Theorems.hex_da.hex_0c.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_ae
import Theorems.hex_a2.hex_f4.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_int
import Theorems.hex_9d.hex_15.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_cpt
import Theorems.hex_ef.hex_54.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_hOf
import Theorems.hex_5d.hex_59.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_conv
import Theorems.hex_de.hex_de.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_unit
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_congr
import Theorems.hex_be.hex_1f.Thm_GlobalTheory_CompanionTheory_ConeHaar_continuous_emb
import Theorems.hex_f2.hex_e8.Thm_GlobalTheory_CompanionTheory_ConeHaar_val_mem
import Theorems.hex_d6.hex_4a.Thm_GlobalTheory_CompanionTheory_ConeHaar_contDiff_hOf
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_CompanionTheory_ConeHaar_sec_val
import Theorems.hex_93.hex_7c.Thm_GlobalTheory_CompanionTheory_ConeHaar_measurable_sec
import Theorems.hex_e3.hex_17.Thm_GlobalTheory_CompanionTheory_ConeHaar_continuous_piG
import Theorems.hex_95.hex_9d.Thm_GlobalTheory_CompanionTheory_ConeHaar_hOf_piG
import Theorems.hex_aa.hex_21.Thm_GlobalTheory_CompanionTheory_ConeHaar_piG_mem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9a.hex_ff.Thm_GlobalTheory_CompanionTheory_ConeLin_cone_lin
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_be.hex_26.Thm_GlobalTheory_T_compact_group_disintegration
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] msK
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_134
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_135
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_136
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_138
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_140
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_143
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_144
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_146
namespace GlobalTheory.CompanionTheory.ConeHaar
theorem _root_.solution : ConeSt := by
  intro n
  obtain ⟨σ₀, hσs, hσ⟩ := cone_chol n
  refine ⟨cone_open n, cone_conv n, fun v => σ₀ (hOf v), ?_, fun v hv => hσ _ hv, ?_⟩
  · exact hσs.comp contDiff_hOf.contDiffOn fun v hv => hv
  intro _ _ μ _
  have hms := measurable_sec σ₀ hσs.continuousOn hσ
  have hact : ∀ g : G n, ∃ a : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ), Measurable a ∧
      Measure.map a (coneMeas n) = coneMeas n ∧ ∀ᵐ x ∂(coneMeas n), ∃ k, g * sec σ₀ hσ x = sec σ₀ hσ (a x) * emb k := by
    intro g
    obtain ⟨T, hT, hdet⟩ := cone_lin n g.val (val_mem g)
    refine ⟨T, (T.continuous_of_finiteDimensional).measurable, cone_meas n g.val (val_mem g) T hT hdet, ?_⟩
    filter_upwards [cone_ae n] with v hv
    have hTv : T v ∈ cone n := by
      show (hOf (T v)).PosDef
      rw [hT]
      exact cone_congr n _ _ (val_mem g) hv
    obtain ⟨u, hu⟩ := cone_unit n (sec σ₀ hσ (T v)).val (g * sec σ₀ hσ v).val (val_mem _) (by
      rw [sec_val σ₀ hσ hTv, hσ _ hTv, hT, Units.val_mul, sec_val σ₀ hσ hv, conjTranspose_mul]
      conv_lhs => rw [← hσ _ hv]
      simp only [Matrix.mul_assoc])
    refine ⟨u, ?_⟩
    apply Units.ext
    rw [hu]
    rfl
  have hfin : ∀ A : Set (G n), IsCompact A → coneMeas n (sec σ₀ hσ ⁻¹' (A * Set.range emb)) < ⊤ := by
    intro A hA
    have hC : IsCompact (piG '' A) := hA.image continuous_piG
    have hCc : piG '' A ⊆ cone n := by
      rintro _ ⟨y, -, rfl⟩
      exact piG_mem y
    have hsub : sec σ₀ hσ ⁻¹' (A * Set.range emb) ∩ cone n ⊆ piG '' A := by
      rintro v ⟨hv, hvc⟩
      obtain ⟨a, ha, _, ⟨k, rfl⟩, hak⟩ := hv
      refine ⟨a, ha, (cone_hOf n).2.1 ?_⟩
      rw [hOf_piG]
      have h1 : (sec σ₀ hσ v).val = a.val * k.1 := by rw [← hak]; rfl
      have h2 := hσ _ hvc
      rw [← sec_val σ₀ hσ hvc, h1, conjTranspose_mul, mul_assoc, ← mul_assoc k.1] at h2
      have h3 : k.1 * k.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 k.2
      rw [h3, one_mul] at h2
      exact h2
    have hz : coneMeas n (cone n)ᶜ = 0 := cone_ae n
    refine lt_of_le_of_lt (measure_mono_ae ?_) (cone_fin n _ hC hCc)
    filter_upwards [cone_ae n] with v hv hv'
    exact hsub ⟨hv', hv⟩
  obtain ⟨c, hc, H⟩ := GlobalTheory.T.compact_group_disintegration (emb (n := n)) continuous_emb (coneMeas n) (sec σ₀ hσ) hms (cone_ne n) hact hfin μ
  refine ⟨c, hc, fun F hF ⟨R, hR⟩ hK => ?_⟩
  have h1 := H (fun y => F y.val) (hF.comp_continuous Units.continuous_val val_mem)
    (HasCompactSupport.intro (cone_cpt n R) fun y hy => hR _ (val_mem y) (not_le.1 hy))
    (fun y k => hK _ (val_mem y) k)
  rw [h1, cone_int]
  congr 1
  refine setIntegral_congr_fun (cone_open n).measurableSet fun v hv => ?_
  simp only [sec_val σ₀ hσ hv]
end GlobalTheory.CompanionTheory.ConeHaar
