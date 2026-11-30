-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rho_lower_bound_of_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:51.626787+00:00
-- url     : https://prove2.me/submissions/054af31a-941b-4972-9c74-ba1ed485304b

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_ne
import Theorems.hex_55.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_not_unit
import Theorems.hex_bf.hex_89.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_mem
import Theorems.hex_55.hex_8d.Thm_Formalism_MainNotions_flipOneThree_Pf_be_add
import Theorems.hex_70.hex_ef.Thm_Formalism_MainNotions_flipOneThree_Pf_be_smul
import Theorems.hex_37.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum
import Theorems.hex_ca.hex_b2.Thm_Formalism_MainNotions_flipOneThree_Pf_be_Re_scale
import Theorems.hex_6a.hex_53.Thm_Formalism_MainNotions_flipOneThree_Pf_CCL_le_Nsrc
import Theorems.hex_3a.hex_a1.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__le_Ntgt_e3b439f237f6
import Theorems.hex_33.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_CCL_other
import Theorems.hex_c7.hex_97.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6
import Theorems.hex_11.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_gaussianNumber_prime_pow_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_f2.Thm_Formalism_MainNotions_flipOneThree_Pf_dvd_pow_of_vLEO
import Theorems.hex_88.hex_2f.Thm_Formalism_MainNotions_flipOneThree_Pf_goodRank_core
import Theorems.hex_e3.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hcnt : RestEdgeCount) : RhoLowerBoundLargeConductor := by
  intro p n' R m lam0 _ t c D κ h8 h4 hrho
  refine ⟨h4, fun L hL => ?_⟩
  have hs := R.std
  unfold UnramifiedQuadraticSetting at hs
  have hp0 := RS.p_ne R
  have hpu := RS.p_not_unit R

  obtain ⟨Ne, es, hinj, hes, hNe⟩ := hcnt p n' R (m + 1) (by omega) L hL

  have hdata : ∀ j : Fin Ne, ∃ (k : ℕ) (x : Fin k → Vsp R.Kf lam0)
      (y : Fin k → Module.Dual R.Kf (Vsp R.Kf lam0)) (z : R.O) (P : Matrix (Fin k) (Fin k) R.O),
      (1 - κ) * dL R lam0 ≤ k ∧ (∀ i, x i ∈ CCL R lam0 t c (es j)) ∧
      (∀ i, y i ∈ CCL' R lam0 t c (es j)) ∧ z ≠ 0 ∧ z ∣ (p : R.O) ^ D ∧
      ∀ i l, ∑ l', be p 1 lam0 (x i) (y l') * algebraMap R.O R.Kf (P l' l) =
        if i = l then algebraMap R.O R.Kf z else 0 := by
    intro j
    obtain ⟨k, hk, hfac⟩ := hrho (es j) (hes j).1
    rcases hfac with rfl | ⟨x, y, hx, hy, z, P, hz, hv, hP⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, 1, 0, by simpa using hk, fun i => i.elim0,
        fun i => i.elim0, one_ne_zero, one_dvd _, fun i => i.elim0⟩
    · exact ⟨k, x, y, z, P, hk, hx, hy, hz, dvd_pow_of_vLEO hp0 hpu hz hv, hP⟩
  choose k x y z P hk hx hy hz hzd hP using hdata
  have hzd' : ∀ j, ∃ q : R.O, (p : R.O) ^ D = z j * q := fun j => by
    obtain ⟨q, hq⟩ := hzd j
    exact ⟨q, hq⟩
  choose zq hzq using hzd'

  have hkey : ∀ s s' : (Σ j : Fin Ne, Fin (k j)), ∃ b : R.O,
      be p 1 lam0 (x s.1 s.2) (∑ l', P s'.1 l' s'.2 • y s'.1 l') =
        algebraMap R.O R.Kf ((if s = s' then z s'.1 else 0) + R.w ^ c * b) := by
    rintro ⟨j, i⟩ ⟨j', l⟩
    rw [be_sum R lam0]
    by_cases hj : j = j'
    · subst hj
      refine ⟨0, ?_⟩
      rw [hP j i l]
      by_cases hil : i = l
      · subst hil
        simp
      · have hne : (⟨j, i⟩ : Σ j, Fin (k j)) ≠ ⟨j, l⟩ :=
          fun h => hil (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        simp [hil, hne]
    · have hne : es j ≠ es j' := fun h => hj (hinj h)
      have hxRe : x j i ∈ Re p R.ι R.σ R.w 1 lam0 (es j) := by
        have h := hx j i
        unfold CCL at h
        exact (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).2
      have hb : ∀ l', ∃ b : R.O,
          be p 1 lam0 (x j i) (y j' l') = algebraMap R.O R.Kf (R.w ^ c * b) := fun l' =>
        be_Re_scale R lam0 (es j) c hxRe
          (CCL'_other R lam0 t c (es j') (es j) (hes j).1 ((hes j).2.trans (hes j').2.symm) hne
            (hy j' l'))
      choose b hb using hb
      refine ⟨∑ l', b l' * P j' l' l, ?_⟩
      have hs' : (⟨j, i⟩ : Σ j, Fin (k j)) ≠ ⟨j', l⟩ := fun h => hj (congrArg Sigma.fst h)
      rw [if_neg hs', zero_add, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [hb l', ← map_mul, mul_assoc]
  choose B hB using hkey

  set T : ℕ := ∑ j, k j with hT
  let σE : Fin T ≃ (Σ j : Fin Ne, Fin (k j)) := finSigmaFinEquiv.symm
  have hcount : (1 - κ) * (dimV R.Kf lam0 : ℝ) ≤ (T : ℝ) := by
    have hsum : (Ne : ℝ) * ((1 - κ) * dL R lam0) ≤ (T : ℝ) := by
      have h := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin Ne)) (fun j => (k j : ℝ))
        ((1 - κ) * dL R lam0) (fun j _ => hk j)
      simpa [hT, nsmul_eq_mul, Nat.cast_sum] using h
    have hN0 := gaussianNumber_prime_pow_pos R (m + 1) (by omega)
    have hdim : (0 : ℝ) ≤ dimV R.Kf lam0 := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    by_cases hκ : 1 - κ ≤ 0
    · nlinarith
    · have hκ' : 0 < 1 - κ := lt_of_not_ge hκ
      have hdL0 : 0 ≤ dL R lam0 := by
        unfold dL
        exact div_nonneg hdim hN0.le
      have hdL : dL R lam0 * gaussianNumber (p ^ n') (m + 1) = dimV R.Kf lam0 := by
        unfold dL
        field_simp
      calc (1 - κ) * (dimV R.Kf lam0 : ℝ)
          = (1 - κ) * (dL R lam0 * gaussianNumber (p ^ n') (m + 1)) := by rw [hdL]
        _ ≤ (1 - κ) * (dL R lam0 * Ne) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNe hdL0) hκ'.le
        _ = (Ne : ℝ) * ((1 - κ) * dL R lam0) := by ring
        _ ≤ T := hsum
  have hYmem : ∀ l : Fin T, (∑ l', P (σE l).1 l' (σE l).2 • y (σE l).1 l') ∈
      Ntgt p n' R.ι R.σ R.w 1 lam0 t L := by
    intro l
    have h1 : (∑ l', P (σE l).1 l' (σE l).2 • y (σE l).1 l') ∈ CCL' R lam0 t c (es (σE l).1) :=
      Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (hy _ l')
    have h2 := CCL'_le_Ntgt R lam0 t c (es (σE l).1) h1
    rwa [(hes (σE l).1).2] at h2

  set P' : Matrix (Fin T) (Fin T) R.O := fun i l =>
    (if i = l then 1 else 0) + zq (σE l).1 * R.w ^ (c - 2 * D) * B (σE i) (σE l) with hP'
  have hPunit : IsUnit P'.det := by
    apply isUnit_det_of_one_add
    intro i l
    have he : P' i l - (1 : Matrix (Fin T) (Fin T) R.O) i l =
        zq (σE l).1 * R.w ^ (c - 2 * D) * B (σE i) (σE l) := by
      rw [hP', Matrix.one_apply]
      ring
    rw [he]
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_left
    exact Ideal.pow_mem_of_mem _ (RS.w_mem R) _ (by omega)
  have hw : R.w ^ c = (p : R.O) ^ D * R.w ^ (c - 2 * D) := by
    rw [← hs.1.w_sq, ← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨T, fun i => es (σE i).1, fun i => x (σE i).1 (σE i).2, fun i => hes _,
    fun i => CCL_le_Nsrc R lam0 t c _ (hx _ _),
    fun i e' he' hs' hne => CCL_other R lam0 t c _ e' he' hs' hne (hx _ _), T, hcount, ?_⟩
  refine goodRank_core (p : R.O) (Ntgt p n' R.ι R.σ R.w 1 lam0 t L)
    (fun i G => be p 1 lam0 (x (σE i).1 (σE i).2) G) D
    (fun i G G' => be_add R lam0 _ G G') (fun i a G => be_smul R lam0 _ a G)
    (fun l => ∑ l', P (σE l).1 l' (σE l).2 • y (σE l).1 l') hYmem P'
    (fun l => z (σE l).1) (fun l => zq (σE l).1) (fun l => by rw [mul_comm, ← hzq]) ?_ hPunit
  intro i l
  show be p 1 lam0 (x (σE i).1 (σE i).2) (∑ l', P (σE l).1 l' (σE l).2 • y (σE l).1 l') = _
  rw [hB (σE i) (σE l)]
  simp only [Equiv.apply_eq_iff_eq]
  congr 1
  simp only [hP']
  rw [hw, hzq (σE l).1]
  by_cases h : i = l
  · subst h
    simp only [if_true]
    ring
  · simp only [h, if_false]
    ring
end Formalism.MainNotions.flipOneThree.Pf
