-- Prove2me | solution 1 for GlobalTheory.JointHarm.MinorBottom.exists_joint_bottom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:48:03.014945+00:00
-- url     : https://prove2.me/submissions/146e50d9-d48e-4272-b3e2-079871852063

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMinorProductTranslateJointLowestWeight
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_JointHarm_MinorBottom_revTail_val
import Theorems.hex_aa.hex_34.Thm_GlobalTheory_JointHarm_MinorBottom_revTail_mul_self
import Theorems.hex_3b.hex_97.Thm_GlobalTheory_JointHarm_MinorBottom_perm_mem_Kset
import Theorems.hex_11.hex_f5.Thm_GlobalTheory_JointHarm_MinorBottom_Kset_KC
import Theorems.hex_08.hex_5d.Thm_GlobalTheory_JointHarm_MinorBottom_KC_one
import Theorems.hex_5c.hex_b2.Thm_GlobalTheory_JointHarm_MinorBottom_KC_inv_transpose
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_JointHarm_MinorBottom_det_lo
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_JointHarm_MinorBottom_inv_transpose_lo
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_JointHarm_MinorBottom_eigen
import Theorems.hex_4a.hex_c1.Thm_GlobalTheory_JointHarm_MinorBottom_isUnit_diag_exp
import Theorems.hex_38.hex_32.Thm_GlobalTheory_JointHarm_MinorBottom_mulSingle_cases
import Theorems.hex_72.hex_38.Thm_GlobalTheory_JointHarm_MinorBottom_isLo_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_10.hex_19.Thm_GlobalTheory_JointHarm_fact_one_mul_adj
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MinorBottom
namespace GlobalTheory.JointHarm.MinorBottom
theorem _root_.solution : ∀ (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (x₁ x₂ x₃ : D.what₂.Tau → ℤ), m ≤ n → (∀ τ, p τ + q τ = m) → (∀ τ a, ε τ a = decide ((a : ℕ) < p τ)) → (∀ τ a b, a ≤ b → b < p τ → ap τ b ≤ ap τ a) → (∀ τ a b, a ≤ b → b < q τ → am τ b ≤ am τ a) → ∃ (κ : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (Δ' : PolF D m n), (∀ τ, κ τ ∈ Formalism.REAL.Kset (ε τ)) ∧ fact ε x₁ x₂ x₃ κ 1 Δ' = delta p q ap am ∧ IsBotFam ε (factK n ε x₁ x₂ x₃) (fun τ a => -(wtK (p τ) (ap τ) (am τ) (x₁ τ) (x₂ τ) a : ℝ)) Δ' ∧ IsBotFam (fun _ => allPos n) (factU ε x₁ x₂ x₃) (fun τ j => (wtU (p τ) (q τ) (ap τ) (am τ) (x₃ τ) j : ℝ)) Δ' := by
  intro D m n ε p q ap am x₁ x₂ x₃ hmn hpq hε hap ham
  have hE := eigen D m n ε p q ap am x₁ x₂ x₃ hmn hpq hε hap ham
  obtain ⟨hone, hmul, -⟩ := GlobalTheory.JointHarm.fact_one_mul_adj D m n ε x₁ x₂ x₃
  have hσ : ∀ τ a, ε τ (revTail m (p τ) a) = ε τ a := by
    intro τ a
    rw [hε, hε, revTail_val]
    split_ifs with h <;> simp [h]
  set κ : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ := fun τ => (revTail m (p τ)).permMatrix ℂ with hκ
  have hκK : ∀ τ, κ τ ∈ Formalism.REAL.Kset (ε τ) := fun τ => perm_mem_Kset _ _ (hσ τ)
  have hκ2 : κ * κ = 1 := by
    funext τ
    simp [hκ, ← Matrix.permMatrix_mul, revTail_mul_self]
  have h1 : ∀ τ, IsUnit ((1 : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) τ) := fun _ => isUnit_one
  set Δ' : PolF D m n := fact ε x₁ x₂ x₃ κ 1 (delta p q ap am : PolF D m n) with hΔ
  have hK : ∀ τ (g : Matrix (Fin m) (Fin m) ℂ), g ∈ GlobalTheory.Dec.KC (ε τ) → GlobalTheory.Dec.IsLo g →
      factK n ε x₁ x₂ x₃ (Pi.mulSingle τ g) Δ' =
        (∏ a, (g a a)⁻¹ ^ wtK (p τ) (ap τ) (am τ) (x₁ τ) (x₂ τ) a) • Δ' := by
    intro τ g hg hl
    have hg' := mulSingle_cases (fun i g => g ∈ GlobalTheory.Dec.KC (ε i) ∧ GlobalTheory.Dec.IsLo g) τ g ⟨hg, hl⟩
      (fun i => ⟨KC_one _, isLo_one _⟩)
    have hi := fun i => inv_transpose_lo (hg' i).1.1 (hg' i).2
    rw [factK, hE _ 1 (fun i => KC_inv_transpose (hg' i).1) (fun i => (hi i).1) ?_
      (fun i => ⟨isUnit_one, isLo_one _⟩)]
    · congr 1
      rw [Finset.prod_eq_single τ]
      · simp only [(hi τ).2]
        simp
      · intro i _ hne
        simp [hne]
      · simp
    · intro i a
      have := ((Matrix.isUnit_iff_isUnit_det _).1 (hg' i).1.1).ne_zero
      rw [det_lo (hg' i).2, Finset.prod_ne_zero_iff] at this
      rw [(hi i).2]
      exact inv_ne_zero (this a (Finset.mem_univ _))
  have hU : ∀ τ (g : Matrix (Fin n) (Fin n) ℂ), IsUnit g → GlobalTheory.Dec.IsLo g →
      factU ε x₁ x₂ x₃ (Pi.mulSingle τ g) Δ' =
        (∏ j, g j j ^ wtU (p τ) (q τ) (ap τ) (am τ) (x₃ τ) j) • Δ' := by
    intro τ g hg hl
    have hg' := mulSingle_cases (fun _ g => IsUnit g ∧ GlobalTheory.Dec.IsLo g) τ g ⟨hg, hl⟩
      (fun i => ⟨isUnit_one, isLo_one _⟩)
    rw [factU, hE 1 _ (fun i => KC_one _) ?_ (fun i a => by simp) hg']
    · congr 1
      rw [Finset.prod_eq_single τ]
      · simp
      · intro i _ hne
        simp [hne]
      · simp
    · intro i a b hab
      by_contra h
      exact hab (Matrix.one_apply_ne (fun e => h e.le))
  have hdl : ∀ {l : ℕ} (v : Fin l → ℂ), GlobalTheory.Dec.IsLo (Matrix.diagonal v) :=
    fun v _ _ h => Matrix.diagonal_apply_ne _ (ne_of_lt h)
  refine ⟨κ, Δ', hκK, ?_, fun τ => ⟨fun g hg hl => ?_, fun θ => ?_⟩, fun τ => ⟨fun g hg hl => ?_, fun θ => ?_⟩⟩
  · rw [hΔ, ← Module.End.mul_apply, ← hmul _ _ _ _ (fun τ => Kset_KC (hκK τ)) (fun τ => Kset_KC (hκK τ)) h1 h1,
      hκ2, mul_one, hone, Module.End.one_apply]
  · have := hK τ g hg (fun i j h => (hl i j).1 h)
    simpa [fun a => (hl a a).2 rfl] using this
  · refine (hK τ _ ⟨isUnit_diag_exp θ, ?_⟩ (hdl _)).trans ?_
    · simp [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal, mul_comm]
    · congr 1
      simp only [Matrix.diagonal_apply_eq, ← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
  · have := hU τ g hg.1 (fun i j h => (hl i j).1 h)
    simpa [fun a => (hl a a).2 rfl] using this
  · refine (hU τ _ (isUnit_diag_exp θ) (hdl _)).trans ?_
    congr 1
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_int_mul, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
end GlobalTheory.JointHarm.MinorBottom
