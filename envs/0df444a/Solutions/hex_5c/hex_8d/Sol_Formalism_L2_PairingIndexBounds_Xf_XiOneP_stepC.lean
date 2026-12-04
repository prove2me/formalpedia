-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.stepC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:26.768592+00:00
-- url     : https://prove2.me/submissions/61f3ee43-5bd5-46b7-9bd2-fd0a5a52dbf0

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_fd.hex_f1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_lamC_phi_zero_eq
import Theorems.hex_8b.hex_cb.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_nat_coprime
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow
import Theorems.hex_f1.hex_3a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_dvd_of_normC
import Theorems.hex_f3.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_Lp_le_one
import Theorems.hex_e4.hex_55.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_eq_one_of_close
import Theorems.hex_f2.hex_90.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_pzpow_lt_one
import Theorems.hex_a2.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_La_le_loc
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (hPsi : InducedCMType D) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {r : ℕ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (p n : ℕ) [hp : Fact p.Prime]
    (hLoc : LocBasis D p (YYl D L L') b) (hδ : δ ≠ 0)
    (lam : Qbar →+* ℂ_[p]) (ε : 𝓞 D.host.K) (hId : IsIdem D lam (2 * n + 2) ε)
    (y : Fin r → Fin (p ^ n))
    (hmem : liftY D (tor0 D cc δ) δ p n ε b y ∈ La D (tor0 D cc δ) L L') : y = 0 := by
  obtain ⟨B, s, κ, hB, hs, hsB⟩ := La_le_loc hPsi hLoc hmem
  unfold liftY at hB
  have h1 := smul_right_injective (VC D N N') hδ hB
  let τ0 : D.what₂.Tau := D.eTau.symm ⟨1, (D.R.Psi).one_mem⟩
  have hB0 : ((((ε : D.host.K) : D.host.E) / (p : D.host.E) ^ n) •
      ∑ j, (((y j : ℕ) : D.host.E)) • b j) = B := by
    funext i j
    have := congrFun (congrFun (congrFun h1 τ0) i) j
    exact (embT D τ0).injective this
  rw [← hB0] at hsB
  have hp0K : (p : D.host.K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set g : Fin r → D.host.K := fun j =>
    (s : D.host.K) * (ε : D.host.K) / (p : D.host.K) ^ n * ((y j : ℕ) : D.host.K) - (κ j : D.host.K) with hg
  have hsum : ∑ j, g j • b j = 0 := by
    have hc : ∀ j, g j • b j = ((g j : D.host.K) : D.host.E) • b j := fun j =>
      (algebraMap_smul D.host.E (g j) (b j)).symm
    simp_rw [hc]
    rw [← sub_eq_zero.mpr hsB, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [hg, oE]
    push_cast
    ring
  have hgj := Fintype.linearIndependent_iff.mp hLoc.1 g hsum
  funext j
  have hj := hgj j
  simp only [hg, sub_eq_zero] at hj
  have hE : (s : D.host.E) * oE D ε * ((y j : ℕ) : D.host.E) = (p : D.host.E) ^ n * oE D (κ j) := by
    have := congrArg (fun x : D.host.K => (x : D.host.E)) hj
    have hp0E : (p : D.host.E) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    unfold oE
    rw [← this]
    push_cast
    field_simp
  have hC := congrArg (Lp D lam) hE
  rw [map_mul, map_mul, map_natCast, map_natCast, map_mul, map_pow, map_natCast] at hC
  obtain ⟨h1', -⟩ := hId
  rw [lamC_phi_zero_eq] at h1'
  have hε1 : ‖Lp D lam (oE D ε)‖ = 1 :=
    norm_eq_one_of_close (lt_of_le_of_lt h1' (pzpow_lt_one (by omega)))
  have hnorm : ‖((y j : ℕ) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    have := congrArg norm hC
    rw [norm_mul, norm_mul, norm_mul, normC_nat_coprime hs, hε1, one_mul, one_mul, normC_p_pow] at this
    rw [this]
    calc _ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (norm_Lp_le_one D lam (κ j)) (by positivity)
      _ = _ := mul_one _
  have hdvd : ((p ^ n : ℕ) : ℤ) ∣ ((y j : ℕ) : ℤ) := by
    have := dvd_of_normC (p := p) (k := ((y j : ℕ) : ℤ)) (n := n) (by rw [Int.cast_natCast]; exact hnorm)
    exact_mod_cast this
  have hdvd' : p ^ n ∣ (y j : ℕ) := Int.natCast_dvd_natCast.mp hdvd
  have := Nat.eq_zero_of_dvd_of_lt hdvd' (y j).isLt
  exact Fin.ext (by simpa using this)
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
