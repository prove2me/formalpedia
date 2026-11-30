-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.top_degree_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:53.159968+00:00
-- url     : https://prove2.me/submissions/fdb53772-ef8f-4a8f-92ec-f483e96b6675

import Definitions.hex_3f.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantMultihomogeneous
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Theorems.hex_5c.hex_7d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_LL_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_1a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_RRdeg_eq_Pol
import Theorems.hex_59.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_monomial
import Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_mul
import Theorems.hex_cf.hex_94.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_prod
import Theorems.hex_38.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le_eFr
import Theorems.hex_ed.hex_45.Thm_Formalism_MainNotions_SelectionLemmas_Pf_multideg_imgMon
import Theorems.hex_df.hex_36.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segDeg_eq_Pol
import Theorems.hex_2d.hex_db.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_eq_multideg
import Theorems.hex_4f.hex_e0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_supp_aeval_pow
import Theorems.hex_ab.hex_d0.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : TopDegreeComparison := by
  intro p n' r K _ _ _ X O _ _ hX b y l hy hl hdeg hne j0 hj0 z hz
  classical
  have hV := hX.valid
  have hj0' : j0 < X.F.J := Finset.mem_range.mp hj0
  have hzz := hz
  unfold Frames.LLset at hzz
  rw [Finset.mem_filter, Finset.mem_Ioo] at hzz
  obtain ⟨⟨hz1, hz2⟩, hzT⟩ := hzz
  have hzW : ¬ X.F.IsW (j0 : ℤ) z := not_le.mpr hz1
  have hzl : z ∈ X.F.letters (j0 : ℤ) := by
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(fr_zero_le_eFr hV _).trans hz1.le, hz2.le.trans (fr_zero_le_eFr hV _)⟩, hzT⟩
  set t := posOf n' z with ht
  set P : ℕ := p ^ (X.F.dist (j0 : ℤ) z + X.Rj p K (j0 : ℤ)) with hP
  have hδ : ∀ j ∈ Finset.range X.F.J, DegAt t (if j = j0 then P * b j0 z else 0) (X.phc p K O (j : ℤ) (y j)) := by
    intro j hj m' hm'
    have hj' : j < X.F.J := Finset.mem_range.mp hj
    obtain ⟨m, hm, rfl⟩ := supp_aeval_pow (fun v : ℤ × Fin (r + K) => (posOf n' v.1, v.2))
      (fun v => p ^ (X.F.dist (j : ℤ) v.1 + X.Rj p K (j : ℤ))) (y j) hm'
    have hsup := XX'_supported O X.F (j : ℤ) _ _ _ (hy j).1.1
    have hT : ∀ v ∈ m.support, v.1 ∈ X.F.letters (j : ℤ) := by
      intro v hv
      have hvv : v ∈ (y j).vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩
      exact ((mem_supported.mp hsup) (Finset.mem_coe.mpr hvv)).1
    have hPol : y j ∈ Pol O (r + K) (b j) := by rw [← segDeg_eq_Pol]; exact (hy j).1.2
    rw [multideg_imgMon (fun x : ℤ => posOf n' x) (fun x : ℤ => p ^ (X.F.dist (j : ℤ) x + X.Rj p K (j : ℤ))) m t,
      sum_eq_multideg (fun x => if posOf n' x = t then p ^ (X.F.dist (j : ℤ) x + X.Rj p K (j : ℤ)) else 0) m
        (X.F.letters (j : ℤ)) hT]
    by_cases hjj : j = j0
    · subst hjj
      rw [if_pos rfl, Finset.sum_eq_single z]
      · rw [if_pos rfl, mem_Pol_iff.mp hPol m hm z]
      · intro x hx hxz
        rw [if_neg, zero_mul]
        intro h
        exact hxz (LL_unique hV j hj0' z hz j hj' x hx h).2
      · intro h; exact absurd hzl h
    · rw [if_neg hjj]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg, zero_mul]
      intro h
      exact hjj (LL_unique hV j0 hj0' z hz j hj' x hx h).1
  have hU := degAt_mul (degAt_prod _ _ _ hδ) (degAt_monomial l (1 : O) t)
  rw [Finset.sum_ite_eq' (Finset.range X.F.J) j0, if_pos hj0] at hU
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hm0' := MvPolynomial.mem_support_iff.mpr hm0
  rw [RRdeg_eq_Pol] at hdeg
  have ha' : X.a' p K t = P * b j0 z + multideg l t := (mem_Pol_iff.mp hdeg m0 hm0' t).symm.trans (hU m0 hm0')
  have hP0 : 0 < P := Nat.pow_pos hX.prime.pos
  have hl' : multideg l t ≤ (r + K) * (P - 1) := by
    unfold multideg
    have := Finset.sum_le_card_nsmul Finset.univ (fun c : Fin (r + K) => l (t, c)) (P - 1)
      (fun c _ => Nat.le_sub_one_of_lt (hl (j0 : ℤ) z hzl hzW c))
    simpa using this
  have hrK : 0 < r + K := Nat.add_pos_left (NeZero.pos r) K
  have hlt : X.a' p K t < (b j0 z + (r + K)) * P := by
    rw [ha']
    have : (r + K) * (P - 1) < (r + K) * P := Nat.mul_lt_mul_of_pos_left (by omega) hrK
    nlinarith
  have hltR : (X.a' p K t : ℝ) < ((b j0 z : ℝ) + Dat.k (r := r) K) * (P : ℝ) := by
    unfold Dat.k
    exact_mod_cast hlt
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP0
  have hPe : ((p : ℝ) ^ (X.F.dist (j0 : ℤ) z + X.Rj p K (j0 : ℤ))) = (P : ℝ) := by rw [hP]; push_cast; rfl
  rw [hPe, sub_lt_iff_lt_add, div_lt_iff₀ hPR]
  exact hltR
end Formalism.MainNotions.SelectionLemmas.Pf
