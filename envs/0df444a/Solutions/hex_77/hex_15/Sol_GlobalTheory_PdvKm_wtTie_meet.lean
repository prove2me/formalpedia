-- Prove2me | solution 1 for GlobalTheory.PdvKm.wtTie_meet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:45:43.810787+00:00
-- url     : https://prove2.me/submissions/e186fddd-2808-4832-9730-5725149abdfc

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_46.hex_9d.Thm_GlobalTheory_PdvKm_nu_step_old
import Theorems.hex_0e.hex_ef.Thm_GlobalTheory_PdvKm_nu_step_new
import Theorems.hex_78.hex_02.Thm_GlobalTheory_PdvKm_sSharp_indep
import Theorems.hex_df.hex_f4.Thm_GlobalTheory_PdvKm_sDiv_indep
import Theorems.hex_07.hex_96.Thm_GlobalTheory_PdvKm_nuT_real
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_PdvKm_clause1
import Theorems.hex_33.hex_04.Thm_GlobalTheory_PdvKm_last_real
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_22.hex_17.Thm_Formalism_L2_Ker_jet_in_vv_of_weight
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_e3.hex_ca.Thm_P2M_Formalism_LT_LTL_key__07a773ad9047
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} (hA : ∀ u i τ, i < D.R.m → Antitone (nuT D u i τ))
include hA
namespace GlobalTheory.PdvKm
theorem _root_.solution {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC}
    {ex : Extra D L hT Gi Gl K Y cX} (t : KerEntTied ex) : t.WtTie (lam hA) (shh D) (nn D) := by
  intro u μ i hi
  refine ⟨fun τ r => clause1 hA u i hi τ r, fun τ => ?_, fun τ => ?_, ?_⟩
  ·
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [shh, if_true]
      rw [sSharp_indep u μ D.what₂.mu0 0 hi τ]; ring
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [shh, if_neg (Nat.succ_ne_zero i'), Nat.add_sub_cancel, nn, if_pos hi]
      rw [sDiv_indep u D.what₂.mu0 μ i' (by omega) τ]
      have := last_real u μ i' hi τ
      have key : (((-(D.chTw u μ).sDiv i' τ + (D.chTw u μ).sSharp (i' + 1) τ) : ℤ) : ℝ) = (((nuT D u (i' + 1) τ (lastI D (i' + 1)) : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast key
  · simp only [shh, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    rw [sDiv_indep u D.what₂.mu0 μ i hi τ]
  · haveI : Infinite D.what₂.LL := Infinite.of_injective (fun n : ℕ => (n : D.what₂.LL)) (fun a b h => by
      have := congrArg D.what₂.embLL h; simp only [map_natCast] at this; exact_mod_cast this)
    refine jet_in_vv_of_weight D.what₂.LL D.what₂.Tau (D.R.N i) (D.R.N (i + 1)) (by unfold Ranks.N; nlinarith) _ _ _ fun τ r => ?_
    unfold extNu
    have hNs : ∀ j, D.R.N (j + 1) = D.R.N j + (D.R.t + 1) := fun j => by unfold Ranks.N; ring
    by_cases h : r.1 < D.R.N i
    · rw [dif_pos h]
      beta_reduce
      rw [clause1 hA u i hi τ ⟨r.1, h⟩]
      by_cases hi1 : i + 1 < D.R.m
      · have e : (lam hA u (i + 1) τ).detShift = (nuT D u (i + 1) τ (lastI D (i + 1)) : ℤ) := by
          simp only [DomWeight.detShift, dif_pos (N_pos D (i + 1)), lam, lamW, if_pos hi1]; rfl
        have e2 : (lam hA u (i + 1) τ).w r = (nuT D u (i + 1) τ r : ℤ) := by simp only [lam, lamW, if_pos hi1]
        simp only [DomWeight.natW, e, e2]
        have A := nuT_real u (i + 1) hi1 τ r
        have B := nuT_real u i hi τ ⟨r.1, h⟩
        have C := last_real u μ i hi1 τ
        have S := nu_step_old D u μ i hi1 τ r.1
        have key : ((nuT D u (i + 1) τ r : ℤ) : ℝ) - ((nuT D u (i + 1) τ (lastI D (i + 1)) : ℤ) : ℝ) = ((nuT D u i τ ⟨r.1, h⟩ : ℤ) : ℝ) := by
          push_cast
          rw [A, B, C, show i + 1 + 1 = i + 2 from rfl]
          linarith
        have key' : (nuT D u (i + 1) τ r : ℤ) - nuT D u (i + 1) τ (lastI D (i + 1)) = nuT D u i τ ⟨r.1, h⟩ := by exact_mod_cast key
        omega
      · have him : i = D.R.m - 1 := by omega
        subst him
        have hm1 : ¬ (D.R.m - 1 + 1 < D.R.m) := by omega
        have hm2 : D.R.m - 1 + 1 = D.R.m := by have := D.R.two_le_m; omega
        have hl : ¬ (D.R.m - 1 + 1 = D.R.m ∧ D.R.N (D.R.m - 1 + 1) - 1 < D.R.N (D.R.m - 1)) := by
          rintro ⟨-, h2⟩; have := hNs (D.R.m - 1); omega
        have e : (lam hA u (D.R.m - 1 + 1) τ).detShift = 0 := by
          simp only [DomWeight.detShift, dif_pos (N_pos D _), lam, lamW, if_neg hm1]
          exact dif_neg hl
        have e2 : (lam hA u (D.R.m - 1 + 1) τ).w r = (nuT D u (D.R.m - 1) τ ⟨r.1, h⟩ : ℤ) := by
          simp only [lam, lamW, if_neg hm1]
          exact dif_pos ⟨hm2, h⟩
        simp only [DomWeight.natW, e, e2, sub_zero, Int.toNat_natCast]
    · rw [dif_neg h]
      by_cases hi1 : i + 1 < D.R.m
      · have e : (lam hA u (i + 1) τ).detShift = (nuT D u (i + 1) τ (lastI D (i + 1)) : ℤ) := by
          simp only [DomWeight.detShift, dif_pos (N_pos D (i + 1)), lam, lamW, if_pos hi1]; rfl
        have e2 : (lam hA u (i + 1) τ).w r = (nuT D u (i + 1) τ r : ℤ) := by simp only [lam, lamW, if_pos hi1]
        simp only [DomWeight.natW, e, e2]
        have hr : r.1 < D.R.N i + (D.R.t + 1) := by have := r.2; have := hNs i; omega
        have A := nuT_real u (i + 1) hi1 τ r
        have C := last_real u μ i hi1 τ
        have S := nu_step_new D u μ i hi1 τ (r.1 - D.R.N i) (by omega)
        rw [show D.R.N i + (r.1 - D.R.N i) = r.1 by omega] at S
        have key : ((nuT D u (i + 1) τ r : ℤ) : ℝ) = ((nuT D u (i + 1) τ (lastI D (i + 1)) : ℤ) : ℝ) := by
          push_cast
          rw [A, C, show i + 1 + 1 = i + 2 from rfl, S]
        have key' : (nuT D u (i + 1) τ r : ℤ) = nuT D u (i + 1) τ (lastI D (i + 1)) := by exact_mod_cast key
        omega
      · have hm1 : ¬ (i + 1 < D.R.m) := hi1
        have e : (lam hA u (i + 1) τ).detShift = 0 := by
          simp only [DomWeight.detShift, dif_pos (N_pos D _), lam, lamW, if_neg hm1]
          refine dif_neg ?_
          rintro ⟨h1, h2⟩; have := hNs i; have : D.R.m - 1 = i := by omega
          rw [this] at h2; omega
        have e2 : (lam hA u (i + 1) τ).w r = 0 := by
          simp only [lam, lamW, if_neg hm1]
          refine dif_neg ?_
          rintro ⟨h1, h2⟩; have : D.R.m - 1 = i := by omega
          rw [this] at h2; exact h h2
        simp only [DomWeight.natW, e, e2, sub_zero]; rfl
end GlobalTheory.PdvKm
