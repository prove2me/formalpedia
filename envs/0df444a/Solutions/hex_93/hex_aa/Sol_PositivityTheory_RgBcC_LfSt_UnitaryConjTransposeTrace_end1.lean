-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace.end1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:43.723982+00:00
-- url     : https://prove2.me/submissions/d97cd0ef-f0f0-4ac3-88b4-5b3bed7da196

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompactStatement
import Definitions.hex_90.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructureStatement
import Definitions.hex_bc.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ConjTransposeMemGLs
import Theorems.hex_d3.hex_d1.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_contOn_inv
import Theorems.hex_37.hex_08.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_inv_mem_GLs
import Theorems.hex_5f.hex_99.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_conjTranspose_mem_GLs
import Theorems.hex_1c.hex_1e.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_tw_mem
import Theorems.hex_41.hex_f5.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_val_mem
import Theorems.hex_17.hex_ac.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_tw_val
import Theorems.hex_21.hex_36.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_trL_apply
import Theorems.hex_01.hex_cb.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_trL_cont
import Theorems.hex_e9.hex_b3.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_trL_mul_comm
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_sigma_mem
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_f2.hex_e8.Thm_GlobalTheory_CompanionTheory_ConeHaar_val_mem
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_CompanionTheory_TopClass_tw_val
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_T_length_function_compact
import Theorems.hex_50.hex_c3.Thm_GlobalTheory_T_positive_cone_structure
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
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
theorem _root_.solution : End1 := by
  intro n lam E Fr ε ι S Γ T hCx _ _ μ _ σ c hσ hσ2 hform k hk hkeq hkΓ d R hR
  set Fm : Mat n → ℂ := fun y => trL E.V (k (y⁻¹ * d.val * yᴴ⁻¹) * T) with hFm
  have hdG := val_mem d
  have harg : ContinuousOn (fun y : Mat n => y⁻¹ * d.val * yᴴ⁻¹) (GLs n) :=
    (contOn_inv.mul continuousOn_const).mul
      (contOn_inv.comp (continuous_id.matrix_conjTranspose).continuousOn fun y hy => conjTranspose_mem_GLs hy)
  have hFmcont : ContinuousOn Fm (GLs n) :=
    (trL_cont E.V).comp_continuousOn ((hk.comp harg fun y hy => tw_mem hy hdG).mul continuousOn_const)
  have hFmsupp : ∃ R, ∀ y ∈ GLs n, R < lg y → Fm y = 0 :=
    ⟨R, fun y hy h => by simp only [hFm, hR y hy h, zero_mul, map_zero]⟩
  have hFmK : ∀ y ∈ GLs n, ∀ kk : Matrix.unitaryGroup (Fin n) ℂ, Fm (y * kk.1) = Fm y := by
    intro y hy kk
    have hu : kk.1ᴴ * kk.1 = 1 := Matrix.UnitaryGroup.star_mul_self kk
    have hu' : kk.1 * kk.1ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp kk.2
      simpa [Matrix.star_eq_conjTranspose] using this
    have hinv : kk.1⁻¹ = kk.1ᴴ := Matrix.inv_eq_left_inv hu
    have hinvH : kk.1ᴴ⁻¹ = kk.1 := Matrix.inv_eq_left_inv hu'
    have e : (y * kk.1)⁻¹ * d.val * (y * kk.1)ᴴ⁻¹ = (kk⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * (y⁻¹ * d.val * yᴴ⁻¹) * kk.1 := by
      rw [Matrix.mul_inv_rev, Matrix.conjTranspose_mul, Matrix.mul_inv_rev, hinvH, hinv]
      have : (kk⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = kk.1ᴴ := by
        rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
      rw [this]
      simp only [Matrix.mul_assoc]
    simp only [hFm]
    rw [e, hkeq _ (tw_mem hy hdG)]
    rw [show E.ρ kk⁻¹ * k (y⁻¹ * d.val * yᴴ⁻¹) * E.ρ kk * T = E.ρ kk⁻¹ * (k (y⁻¹ * d.val * yᴴ⁻¹) * T) * E.ρ kk by
      rw [mul_assoc (E.ρ kk⁻¹ * k _) (E.ρ kk) T, ← hCx.TK kk]; simp only [mul_assoc]]
    rw [trL_mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hcone : ∀ v ∈ cone n, trL E.V (Γ * S 1 * Kc σ c Fr k Γ T d.val (v, v)) =
      ((c : ℂ) * ((hOf v).det ^ n)⁻¹) * Fm (σ v) := by
    intro v hv
    have hx := sigma_mem hσ2 hv
    simp only [Kc, Kf, hCx.S1, mul_one, mul_smul_comm, map_smul, smul_eq_mul, hFm]
    congr 1
    have hw := tw_mem hx hdG
    have h1 : Fr (σ v)⁻¹ * Fr (σ v) = 1 := by
      rw [← hCx.mul _ (inv_mem_GLs hx) _ hx, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx), hCx.one]
    calc trL E.V (Γ * (Fr (σ v) * k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹))
        = trL E.V (Fr (σ v) * (Γ * k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹)) := by
          rw [show Γ * (Fr (σ v) * k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹) =
              (Γ * Fr (σ v)) * (k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹) by simp only [mul_assoc],
            hCx.ΓFr _ hx]
          simp only [mul_assoc]
      _ = trL E.V ((Γ * k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * Γ * T * Fr (σ v)⁻¹) * Fr (σ v)) := trL_mul_comm _ _
      _ = trL E.V (k ((σ v)⁻¹ * d.val * (σ v)ᴴ⁻¹) * T) := by
          rw [mul_assoc _ (Fr (σ v)⁻¹), h1, mul_one, hkΓ _ hw, mul_assoc (k _) Γ Γ, hCx.Γsq, mul_one]
  have hcontTw : Continuous (fun x : G n => (x : Mat n)⁻¹ * d.val * (x : Mat n)ᴴ⁻¹) :=
    ((contOn_inv.comp_continuous Units.continuous_val val_mem).mul continuous_const).mul
      (contOn_inv.comp_continuous (Units.continuous_val.matrix_conjTranspose) fun x => conjTranspose_mem_GLs (val_mem x))
  have hphi : (fun x : G n => phiOf E T k (tw x d)) = fun x : G n => Fm (x : Mat n) := by
    funext x
    simp only [phiOf, hFm, trL_apply, tw_val]
  have hcont : Continuous (fun x : G n => Fm (x : Mat n)) :=
    (trL_cont E.V).comp ((hk.comp_continuous hcontTw fun x => tw_mem (val_mem x) hdG).mul continuous_const)
  have hcs : HasCompactSupport (fun x : G n => Fm (x : Mat n)) := by
    refine HasCompactSupport.intro (GlobalTheory.T.length_function_compact n R) fun x hx => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hx
    simp only [hFm, hR _ (val_mem x) hx, zero_mul, map_zero]
  refine ⟨hphi ▸ hcont.integrable_of_hasCompactSupport hcs, ?_⟩
  rw [hphi, hform Fm hFmcont hFmsupp hFmK, ← integral_const_mul]
  refine setIntegral_congr_fun (GlobalTheory.T.positive_cone_structure n).1.measurableSet (fun v hv => ?_)
  rw [show Γ * S 1 * Kc σ c Fr k Γ T d.val (v, v) = Γ * S 1 * Kc σ c Fr k Γ T d.val (v, v) from rfl]
  have := hcone v hv
  simp only [trL_apply] at this
  rw [this]; ring
end PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
