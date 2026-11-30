-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.uShell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:49.906644+00:00
-- url     : https://prove2.me/submissions/2c87298f-9b18-431a-b5b0-63f04757c9d7

import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Definitions.hex_6e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_PsdLeftZero
import Theorems.hex_d6.hex_d4.Thm_PositivityTheory_RgUd_Form_U_Shell_psd_left_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_SplitWeil_nabs_le_iff
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_d3.hex_00.Thm_PositivityTheory_RgUd_Form_U_Shell_B_avgL
import Theorems.hex_d6.hex_15.Thm_PositivityTheory_RgUd_Form_U_Shell_B_scalAt
import Theorems.hex_e6.hex_48.Thm_PositivityTheory_RgUd_Form_U_Shell_FixH_smul
import Theorems.hex_82.hex_01.Thm_PositivityTheory_RgUd_Form_U_Shell_IsTr_smul
import Theorems.hex_e5.hex_bd.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_apply
import Theorems.hex_91.hex_e3.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_of_inv
import Theorems.hex_6f.hex_f9.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_smul
import Theorems.hex_7b.hex_d8.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_sub_mem
import Theorems.hex_04.hex_15.Thm_PositivityTheory_RgUd_Form_U_Shell_avg_eq
import Theorems.hex_6e.hex_dd.Thm_PositivityTheory_RgUd_Form_U_Shell_ball_pow_mono
import Theorems.hex_27.hex_88.Thm_PositivityTheory_RgUd_Form_U_Shell_colEl_avgL
import Theorems.hex_5b.hex_79.Thm_PositivityTheory_RgUd_Form_U_Shell_colEl_twKer
import Theorems.hex_fc.hex_a6.Thm_PositivityTheory_RgUd_Form_U_Shell_derKer_le
import Theorems.hex_5d.hex_b3.Thm_PositivityTheory_RgUd_Form_U_Shell_exists_mem_ball
import Theorems.hex_bd.hex_6b.Thm_PositivityTheory_RgUd_Form_U_Shell_exists_tr
import Theorems.hex_1b.hex_c0.Thm_PositivityTheory_RgUd_Form_U_Shell_isOpen_stab
import Theorems.hex_c3.hex_09.Thm_PositivityTheory_RgUd_Form_U_Shell_scl_ball
import Theorems.hex_59.hex_c7.Thm_PositivityTheory_RgUd_Form_U_Shell_sum_translate
import Theorems.hex_ff.hex_27.Thm_PositivityTheory_RgUd_Form_U_Shell_tendsto_ball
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution : UShell k := by
  intro ψ _ _ m N h V _ _ π hπ s B hLvl hAtom z c v hz hzv hv
  obtain ⟨hpsd, hkill, hmir⟩ := hLvl
  classical
  set lam : ℝ := nabs k z ^ (((m : ℝ) + 1) * s) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos (nabs_pos k z) _
  by_contra hcon
  push Not at hcon
  have hzv1 : valuation k (z : k) < 1 := by
    by_contra hge
    push Not at hge
    have h1 := (nabs_le_iff (1 : kˣ) z).2 (by simpa using hge)
    have h2 : nabs k (1 : kˣ) = 1 := by simp [nabs]
    linarith
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Submodule.mem_sup.1 (derKer_le ψ h π hzv)
  have hgv : π (scalAt k (m + 1) N (by omega) z) v = c • v + (w1 + w2) := by rw [hw12]; abel

  have hP : ∀ y ∈ Submodule.span ℂ {w | ∃ (x : Fin (m + 1) → k) (u : V), w = π (colEl k m N h x) u - u},
      ∃ n : ℕ, ∃ H₀ : AddSubgroup (Fin (m + 1) → k), IsOpen (H₀ : Set (Fin (m + 1) → k)) ∧
        ∀ t, n ≤ t → ∀ H T, IsTr (ball m (z⁻¹ ^ t * 1)) H T → H ≤ H₀ →
          ∑ a ∈ T, π (colEl k m N h a) y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, u, rfl⟩ := hx
      obtain ⟨n, hn⟩ := exists_mem_ball m z hzv1 1 a
      refine ⟨n, stab h π u, isOpen_stab h π hπ u, fun t ht H T hT hH => ?_⟩
      have hfix : FixH h π H u := fun b hb => hH hb
      have ha : a ∈ ball m (z⁻¹ ^ t * 1) := ball_pow_mono m z hzv1 1 ht hn
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [← sum_translate hT hfix ha]
      simp only [pi_colEl_add, sub_self]
    | zero =>
      refine ⟨0, ⊤, by rw [AddSubgroup.coe_top]; exact isOpen_univ, fun _ _ _ _ _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, H₀, hH₀, hx⟩ := hx
      obtain ⟨n', H₀', hH₀', hy⟩ := hy
      refine ⟨max n n', H₀ ⊓ H₀', by rw [AddSubgroup.coe_inf]; exact hH₀.inter hH₀', fun t ht H T hT hH => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hx t (le_of_max_le_left ht) H T hT (hH.trans inf_le_left),
        hy t (le_of_max_le_right ht) H T hT (hH.trans inf_le_right), add_zero]
    | smul a x _ hx =>
      obtain ⟨n, H₀, hH₀, hx⟩ := hx
      refine ⟨n, H₀, hH₀, fun t ht H T hT hH => ?_⟩
      simp only [map_smul, ← Finset.smul_sum]
      rw [hx t ht H T hT hH, smul_zero]
  obtain ⟨n₂, H₂, hH₂, hw2P⟩ := hP w2 hw2
  let A : ℕ → AddSubgroup (Fin (m + 1) → k) := fun t => ball m (z⁻¹ ^ (t + n₂) * 1)
  have hA : ∀ t, IsLat (A t) := fun t => isLat_ball m _
  have hAs : ∀ t, scl z (A (t + 1)) = A t := by
    intro t
    show scl z (ball m (z⁻¹ ^ (t + 1 + n₂) * 1)) = ball m (z⁻¹ ^ (t + n₂) * 1)
    rw [scl_ball]
    congr 1
    rw [show t + 1 + n₂ = (t + n₂) + 1 by omega, pow_succ]
    group

  have hR1 : ∀ t, B (avg (1 : AddChar k Circle) h π 0 (A t) (π (scalAt k (m + 1) N (by omega) z) v))
      (π (scalAt k (m + 1) N (by omega) z) v) = ((‖c‖ ^ 2 : ℝ) : ℂ) * B (avg (1 : AddChar k Circle) h π 0 (A t) v) v := by
    intro t
    have hopen : IsOpen ((stab h π v ⊓ stab h π w1 ⊓ stab h π w2 ⊓ H₂ : AddSubgroup (Fin (m + 1) → k)) :
        Set (Fin (m + 1) → k)) := by
      simp only [AddSubgroup.coe_inf]
      exact (((isOpen_stab h π hπ v).inter (isOpen_stab h π hπ w1)).inter (isOpen_stab h π hπ w2)).inter hH₂
    obtain ⟨H, T, hT, hH⟩ := exists_tr (hA t) hopen
    have fv : FixH h π H v := fun b hb => (hH hb).1.1.1
    have fw1 : FixH h π H w1 := fun b hb => (hH hb).1.1.2
    have fw2 : FixH h π H w2 := fun b hb => (hH hb).1.2
    have fw : FixH h π H (w1 + w2) := fun b hb => by rw [map_add, fw1 b hb, fw2 b hb]
    have fgv : FixH h π H (π (scalAt k (m + 1) N (by omega) z) v) := fun b hb => by
      rw [hgv, map_add, map_smul, fv b hb, fw b hb]
    have h2 : avgL h π T w2 = 0 := by
      rw [avgL_apply, hw2P (t + n₂) (by omega) H T hT (fun b hb => (hH hb).2), smul_zero]
    have h1 : avgL h π T w1 ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) := by
      rw [avgL_apply]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => colEl_twKer ψ h π b hw1)
    have hB1 : ∀ y, B (avgL h π T w1) y = 0 := fun y => hkill _ h1 y
    have hB2 : B (avgL h π T v) (w1 + w2) = 0 := by
      rw [B_avgL hmir hT fw, map_add, h2, add_zero, hpsd.1 (avgL h π T w1) v, hB1, map_zero]
    have hQ : avgL h π T (π (scalAt k (m + 1) N (by omega) z) v) = c • avgL h π T v + avgL h π T w1 := by
      rw [hgv, map_add, map_smul, map_add, h2, add_zero]
    have hBs : B (c • avgL h π T v + avgL h π T w1) = c • B (avgL h π T v) + B (avgL h π T w1) := by
      rw [map_add, map_smul]
    rw [avg_eq hT fgv, avg_eq hT fv, hQ, hgv, hBs, LinearMap.add_apply, hB1, add_zero,
      LinearMap.smul_apply, map_add, hB2, add_zero, map_smulₛₗ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]

  have hR2 : ∀ t, B (avg (1 : AddChar k Circle) h π 0 (A t) (π (scalAt k (m + 1) N (by omega) z) v))
      (π (scalAt k (m + 1) N (by omega) z) v) = (lam : ℂ) * B (avg (1 : AddChar k Circle) h π 0 (A (t + 1)) v) v := by
    intro t
    obtain ⟨H, T, hT, hH⟩ := exists_tr (hA (t + 1)) (isOpen_stab h π hπ v)
    have fv : FixH h π H v := fun b hb => hH hb
    rw [← hAs t, avg_eq (hT.smul z) (fv.smul z), avgL_smul, avg_eq hT fv]
    exact B_scalAt h hmir z _ _
  have hrec : ∀ t, (lam : ℂ) * B (avg (1 : AddChar k Circle) h π 0 (A (t + 1)) v) v =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * B (avg (1 : AddChar k Circle) h π 0 (A t) v) v :=
    fun t => (hR2 t).symm.trans (hR1 t)
  have hgrow : ∀ t, ‖B (avg (1 : AddChar k Circle) h π 0 (A 0) v) v‖ ≤
      ‖B (avg (1 : AddChar k Circle) h π 0 (A t) v) v‖ := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      refine ih.trans ?_
      have e := congrArg norm (hrec t)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam0.le,
        Real.norm_of_nonneg (by positivity)] at e
      nlinarith [norm_nonneg (B (avg (1 : AddChar k Circle) h π 0 (A t) v) v),
        norm_nonneg (B (avg (1 : AddChar k Circle) h π 0 (A (t + 1)) v) v),
        mul_nonneg (sub_nonneg.2 hcon) (norm_nonneg (B (avg (1 : AddChar k Circle) h π 0 (A t) v) v))]

  have htend : Filter.Tendsto (fun t => B (avg (1 : AddChar k Circle) h π 0 (A t) v) v) Filter.atTop (nhds 0) := by
    have := (hAtom v v).comp ((tendsto_ball m z hzv1 1).comp (Filter.tendsto_add_atTop_nat n₂))
    exact this
  have ha0 : B (avg (1 : AddChar k Circle) h π 0 (A 0) v) v = 0 := by
    have hn := htend.norm
    rw [norm_zero] at hn
    exact norm_le_zero_iff.1 (ge_of_tendsto' hn hgrow)
  obtain ⟨H, T, hT, hH⟩ := exists_tr (hA 0) (isOpen_stab h π hπ v)
  have fv : FixH h π H v := fun b hb => hH hb
  rw [avg_eq hT fv] at ha0
  have finv : ∀ b ∈ A 0, π (colEl k m N h b) (avgL h π T v) = avgL h π T v := fun b hb => colEl_avgL hT fv hb
  have fQ : FixH h π H (avgL h π T v) := fun b hb => finv b (hT.1 hb)
  have hQQ : B (avgL h π T v) (avgL h π T v) = 0 := by
    have e1 := B_avgL hmir hT (v := v) fQ
    rw [avgL_of_inv hT finv] at e1
    rw [e1, hpsd.1 (avgL h π T v) v, ha0, map_zero]
  have hker : avgL h π T v ∈ LinearMap.ker B :=
    LinearMap.mem_ker.2 (LinearMap.ext fun y => psd_left_zero hpsd hQQ y)
  exact hv (Submodule.mem_sup.2 ⟨v - avgL h π T v, avgL_sub_mem ψ hT v, avgL h π T v, hker, sub_add_cancel v _⟩)
end PositivityTheory.RgUd.Form.U.Shell
