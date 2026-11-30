-- Prove2me | solution 1 for Formalism.MainNotions.J.rank_count_bound_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:17.17192+00:00
-- url     : https://prove2.me/submissions/2b0107bc-741b-4e63-97c2-badf3aa38db1

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Theorems.hex_f9.hex_e2.Thm_Formalism_MainNotions_J_exp_logXuD
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Lv : LevelData D) (C0 C : ℝ) (Δ : ℝ)
    (h4 : StandardLattice.Conclusion4f D Lv) (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (h5v : StandardLattice.VandermondeVariationBound D L.sc C0 C)
    (hB : StandardLattice.DataB D L.sc C0 Δ (fun j ρ => wSz D (j + 1) ρ))
    (hR : RankHyp D) (hT : CountTie D) (hWs : Formalism.MainNotions.SizeWords L) :
    LocalQuadraticParts.HerrExtensionClause L (max C (Real.exp C)) := by
  obtain ⟨hT1, hT2⟩ := hT
  obtain ⟨hG, hSp, hU⟩ := hR
  have hL : 0 < L.sc.L := by
    obtain ⟨hv, hlv, -⟩ := hB
    have hv1 : 1 < D.host.v := lt_of_lt_of_le (by linarith [Real.pi_gt_three]) hv
    linarith [Real.log_pos hv1]
  have hk : 5 ≤ D.R.k := by
    have := D.R.two_le_m
    have := D.R.m_add_three_le_k
    omega
  have hCC : C ≤ max C (Real.exp C) := le_max_left _ _
  have hCe : Real.exp C ≤ max C (Real.exp C) := le_max_right _ _
  have hCpos : 0 < max C (Real.exp C) := lt_of_lt_of_le (Real.exp_pos C) hCe
  have hXu : ∀ u, Real.log (D.mem u).A.Xu = StandardLattice.logXuD D u := by
    intro u
    rw [← exp_logXuD D ⟨hT1, hT2⟩ u, Real.log_exp]
  unfold LocalQuadraticParts.HerrExtensionClause
  refine ⟨fun u => ?_, fun u u' => ?_, ?_⟩
  · have hΓ : 1 ≤ (D.mem u).A.GamP := le_of_lt (D.mem u).A.one_lt_gammaP
    have hGpos : 0 < (D.mem u).A.GamP := by linarith
    have hwin := D.T_win u
    have hlo : Real.exp (StandardLattice.logXuD D u) * (D.mem u).A.GamP ^ (-(2 : ℝ) / (D.R.f * D.R.k)) ≤
        ((D.mem u).A.T : ℝ) := by
      rw [exp_logXuD D ⟨hT1, hT2⟩ u]
      exact hwin.1
    have hhi : ((D.mem u).A.T : ℝ) ≤ Real.exp (StandardLattice.logXuD D u) *
        (D.mem u).A.GamP ^ (-(2 : ℝ) / (D.R.f * D.R.k)) * (1 + 1 / ((D.R.f : ℝ) * D.R.k)) := by
      rw [exp_logXuD D ⟨hT1, hT2⟩ u, mul_comm _ (1 + _)]
      exact hwin.2
    obtain ⟨h1, h2, h3⟩ := h5c Δ _ hB _ hΓ u hlo hhi
    have hrank : ((D.duS u : ℕ) : ℝ) =
        StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f :=
      h4 hG hSp u (hU u).1 (hU u).2
    have hTge : (2 : ℝ) ≤ (D.mem u).A.T := by exact_mod_cast (D.mem u).A.T_prime.two_le
    have hTk : 0 < ((D.mem u).A.T : ℝ) ^ D.R.k - 1 := by
      have : 1 < ((D.mem u).A.T : ℝ) ^ D.R.k := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have hdu : 0 < StandardLattice.duStarU D u := by
      rw [← hT1 u]
      exact_mod_cast (D.mem u).A.duStar_pos
    have hDs : (D.mem u).A.Dstar = StandardLattice.DstarD D := by rw [D.Dstar_eq u, hT2]
    have hDpos : 0 < StandardLattice.DstarD D := by
      rw [← hDs]
      exact (D.mem u).A.Dstar_pos
    have hQ : (D.duS u : ℝ) * (D.mem u).A.GamP ^ 2 / (D.mem u).A.Dstar =
        StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f /
          (StandardLattice.DstarD D * (D.mem u).A.GamP ^ (-(2 : ℝ))) := by
      rw [hrank, hDs, Real.rpow_neg hGpos.le, Real.rpow_two]
      field_simp
    have hQpos : 0 < StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f /
        (StandardLattice.DstarD D * (D.mem u).A.GamP ^ (-(2 : ℝ))) :=
      div_pos (mul_pos hdu (pow_pos hTk _)) (mul_pos hDpos (Real.rpow_pos_of_pos hGpos _))
    rw [abs_le] at h1
    have hQlo : Real.exp (-C) ≤ StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f /
        (StandardLattice.DstarD D * (D.mem u).A.GamP ^ (-(2 : ℝ))) := by
      rw [← Real.exp_log hQpos]
      exact Real.exp_le_exp.mpr h1.1
    have hQhi : StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f /
        (StandardLattice.DstarD D * (D.mem u).A.GamP ^ (-(2 : ℝ))) ≤ Real.exp C := by
      rw [← Real.exp_log hQpos]
      exact Real.exp_le_exp.mpr h1.2
    have hS : (∑ j ∈ SizeData₂.lifts D, (1 / (D.R.f : ℝ)) *
          ∑ ρ : D.what₂.Tau, Real.log (wSz D j ρ * D.host.v / Real.pi)) =
        ∑ j ∈ Finset.range D.R.m, (1 / (D.R.f : ℝ)) *
          ∑ ρ : D.what₂.Tau, Real.log (wSz D (j + 1) ρ * D.host.v / Real.pi) := by
      have himg : SizeData₂.lifts D = (Finset.range D.R.m).image (· + 1) := by
        ext j
        simp only [SizeData₂.lifts, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hj1, hj2⟩
          exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    have hg : (∑ g ∈ L.gTypes, Real.log (g : ℝ)) ≤ ∑ i : Fin 2, Real.log (D.host.g i : ℝ) := by
      rw [Fin.sum_univ_two]
      unfold SizeData₂.gTypes
      by_cases h : D.host.g 0 = D.host.g 1
      · rw [h]
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton]
        linarith [Real.log_natCast_nonneg (D.host.g 1)]
      · rw [Finset.sum_pair h]
    have hX : 0 ≤ L.sc.L + (D.R.m : ℝ) ^ 2 * L.sc.L / D.R.k := by positivity
    have hm : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (max C (Real.exp C))⁻¹ ≤ (Real.exp C)⁻¹ := (inv_le_inv₀ hCpos (Real.exp_pos C)).mpr hCe
        _ = Real.exp (-C) := (Real.exp_neg C).symm
        _ ≤ _ := by rw [hQ]; exact hQlo
    · rw [hQ]
      exact le_trans hQhi hCe
    · calc Real.log ((D.mem u).A.T : ℝ) ≤ C * D.R.m * L.sc.L := h2
        _ ≤ max C (Real.exp C) * D.R.m * L.sc.L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hm) hL.le
    · unfold StandardLattice.lowB at h3
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_right hCC hX, mul_le_mul_of_nonneg_left hg hm]
  · rw [hXu, hXu]
    exact le_trans ((h5v Δ _ hB).2 u u')
      (mul_le_mul_of_nonneg_right hCC (Real.log_natCast_nonneg _))
  · have hW : Fintype.card D.what₂.Word ≤ 2 ^ (D.R.k - 3) := hWs
    exact le_trans hW (Nat.pow_le_pow_right (by norm_num) (by omega))
end Formalism.MainNotions.J
