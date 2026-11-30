-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.midLP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:30:40.199103+00:00
-- url     : https://prove2.me/submissions/f84d8574-950f-4a67-bce3-90cf6e52296a

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_fa.hex_ff.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoL_mono
import Theorems.hex_0f.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_kF_mem
import Theorems.hex_8d.hex_f5.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_kF_nonneg__6e3375492670
import Theorems.hex_a4.hex_c4.Thm_Formalism_MainNotions_flipOneThree_Pf_kF_le_one
import Theorems.hex_48.hex_ce.Thm_Formalism_MainNotions_flipOneThree_Pf_lpprime_of_one_le
import Theorems.hex_95.hex_1a.Thm_Formalism_MainNotions_flipOneThree_Pf_tStar_mono
import Theorems.hex_df.hex_cd.Thm_Formalism_MainNotions_flipOneThree_Pf_topW_base
import Theorems.hex_fa.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_topW_dom
import Theorems.hex_d3.hex_4a.Thm_Formalism_MainNotions_flipOneThree_Pf_topW_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
open Classical
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (h60c : RhoLowerBoundLargeConductor) (h62 : CloudWeightLowerBound) (h63 : ResidueClassCount) : ∀ K C, MidLP K C := by
  intro K C X hF R aw bw lam0 hW t ht
  have hcst := hF.cst
  by_cases h1 : 1 ≤ X.kText K R (fun s => aw s) (fun s => bw s)
  · exact lpprime_of_one_le R 1 lam0 t X.Dp _ X.cStar (by omega) h1
  push_neg at h1
  have heps : 0 ≤ 12 * (X.N : ℝ) * X.k * X.ccl / X.b' :=
    div_nonneg (by unfold Dat.k; positivity) hF.bpos.le

  have hins : X.Inside (fun s => aw s) (fun s => bw s) := by
    by_contra hn
    apply absurd h1
    push_neg
    have := kF_nonneg' X K R (fun s => ((fun s : X.TT => aw s) s + X.ccl).toNat)
      (fun s => ((fun s : X.TT => bw s) s + X.ccl).toNat)
    simp only [Dat.kText, if_neg hn]
    linarith
  have hAs : ∀ s : X.TT, (((aw s - X.ccl).toNat : ℕ) : ℤ) = aw s - X.ccl := fun s =>
    Int.toNat_of_nonneg (by have h3 : (X.a : ℤ) ≤ aw s - X.ccl := (hins s).1; omega)
  have hbl : 0 < X.bl := by linarith [hF.lowb, hF.bpos]
  have hBs : ∀ s : X.TT, (((bw s - X.ccl).toNat : ℕ) : ℤ) = bw s - X.ccl := fun s =>
    Int.toNat_of_nonneg (by
      have h : X.bl ≤ ((bw s - X.ccl : ℤ) : ℝ) := (hins s).2
      have : (0 : ℝ) ≤ ((bw s - X.ccl : ℤ) : ℝ) := by linarith
      exact_mod_cast this)
  have hA2 : (fun s : X.TT => (aw s - X.ccl).toNat + 2 * X.ccl) = fun s : X.TT => (aw s + X.ccl).toNat := by
    funext s
    have h0 := hAs s
    have h2 : (((aw s + X.ccl).toNat : ℕ) : ℤ) = aw s + X.ccl :=
      Int.toNat_of_nonneg (by have h3 : (X.a : ℤ) ≤ aw s - X.ccl := (hins s).1; omega)
    omega
  have hB2 : (fun s : X.TT => (bw s - X.ccl).toNat + 2 * X.ccl) = fun s : X.TT => (bw s + X.ccl).toNat := by
    funext s
    have h0 := hBs s
    have h2 : (((bw s + X.ccl).toNat : ℕ) : ℤ) = bw s + X.ccl :=
      Int.toNat_of_nonneg (by have := hBs s; omega)
    omega
  have r1 : RhoL R (flatW X.m (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat))
      (X.tStar K (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat)) X.c4 (X.D1 K)
      ((1 - X.kF K R (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat)) *
        dL R (flatW X.m (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat))) :=
    RhoL_mono R _ (tStar_mono X K (fun s => Int.toNat_le_toNat (by omega))
      (fun s => Int.toNat_le_toNat (by omega))) le_rfl le_rfl (kF_mem X K R _ _)
  have r2 : RhoL R (flatW X.m (fun s : X.TT => (aw s - X.ccl).toNat + 2 * X.ccl)
        (fun s : X.TT => (bw s - X.ccl).toNat + 2 * X.ccl))
      (X.tStar K (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat)) X.c4 (X.D1 K)
      ((1 - X.kF K R (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat)) *
        dL R (flatW X.m (fun s : X.TT => (aw s - X.ccl).toNat + 2 * X.ccl)
          (fun s : X.TT => (bw s - X.ccl).toNat + 2 * X.ccl))) := by
    rw [hA2, hB2]
    exact kF_mem X K R _ _
  have r62 := h62 X.p X.n' R X.m hF.m2 X.TT X.a X.ccl X.b' aw bw (topW X.TT lam0)
    (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat)
    (topW_base hW.1) (topW_dom hW.2.1) (fun s hs => topW_zero lam0 s hs)
    (fun s => ⟨hAs s, hBs s⟩) hF.bpos
    (fun s => ⟨by
        have h0 := hAs s
        have h3 : (X.a : ℤ) ≤ aw s - X.ccl := (hins s).1
        have : X.a ≤ (aw s - X.ccl).toNat := by omega
        have : (X.a : ℝ) ≤ ((aw s - X.ccl).toNat : ℝ) := by exact_mod_cast this
        linarith [hF.lowa],
      by
        have h0 : (((bw s - X.ccl).toNat : ℕ) : ℝ) = ((bw s - X.ccl : ℤ) : ℝ) := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (hBs s)
        have : X.bl ≤ ((bw s - X.ccl : ℤ) : ℝ) := (hins s).2
        linarith [hF.lowb]⟩)
    hF.a8 hF.eps
    (X.tStar K (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat)) X.c4 (X.D1 K)
    (X.kF K R (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat))
    (X.kF K R (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat))
    hF.D1nn hF.four_depth_lt_conductor (by show 2 * X.TT.card * X.ccl ≤ X.cStar + 2 * X.TT.card * X.ccl + 2 * X.n' * X.ccl; omega)
    (kF_nonneg' X K R _ _) (kF_le_one X K R _ _) (kF_nonneg' X K R _ _) r1 r2
  have r63 := h63 X.p X.n' R X.m X.TT X.ccl aw bw lam0 hW.1 hW.2.1 _ _ _ _
    (by show 2 * X.n' * X.ccl ≤ X.cStar + 2 * X.TT.card * X.ccl + 2 * X.n' * X.ccl - 2 * X.TT.card * X.ccl; omega)
    r62
  have hc : X.c4 - 2 * X.TT.card * X.ccl - 2 * X.n' * X.ccl = X.cStar := by
    show X.cStar + 2 * X.TT.card * X.ccl + 2 * X.n' * X.ccl - 2 * X.TT.card * X.ccl - 2 * X.n' * X.ccl = X.cStar
    omega
  rw [hc] at r63
  have htt : X.tStar K (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat) +
      2 * X.n' * X.ccl ≤ t := by
    have := hF.tle aw bw hW.2.2
    have h5 : ((X.tStar K (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat) +
        2 * X.n' * X.ccl : ℕ) : ℝ) ≤ t := by push_cast; linarith
    exact_mod_cast h5
  refine h60c X.p X.n' R X.m lam0 hW.2.1 t X.cStar X.Dp _ (by omega) (by omega) ?_
  have hκ : X.kText K R (fun s => aw s) (fun s => bw s) =
      X.kF K R (fun s : X.TT => (aw s - X.ccl).toNat) (fun s : X.TT => (bw s - X.ccl).toNat) +
        2 * X.kF K R (fun s : X.TT => (aw s + X.ccl).toNat) (fun s : X.TT => (bw s + X.ccl).toNat) +
        12 * (X.TT.card : ℝ) * ((X.m : ℝ) + 1) * X.ccl / X.b' := by
    simp only [Dat.kText, if_pos hins]
    rfl
  rw [hκ]
  exact RhoL_mono R lam0 htt hF.dle le_rfl r63
end Formalism.MainNotions.flipOneThree.Pf
