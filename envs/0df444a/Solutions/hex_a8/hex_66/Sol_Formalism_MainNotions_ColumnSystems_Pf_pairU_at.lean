-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pairU_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:04:15.009636+00:00
-- url     : https://prove2.me/submissions/19ede567-22ad-4e11-a0d0-8f2f5bbc0c35

import Definitions.hex_c6.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfUSLines
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Theorems.hex_bb.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairC_le_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_80.hex_ba.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_degree_alternative
import Theorems.hex_00.hex_99.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_degree_prefix_sum
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    PairUAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hI hc j rz ry hd A hA1 hA2 mu lam hP hK i hi
  have hs := hstd X hD hI hc
  have hk5 := hs.k5
  have hk : (0 : ℝ) < X.k := by linarith
  have hkk : X.k = (X.m : ℝ) + 1 := rfl
  have hLK := hs.LaK
  have hN1 : (1 : ℝ) ≤ X.N1 := by exact_mod_cast hs.N1pos
  have hLa1 := hs.La1

  have hdich := (coarse_degree_alternative le_rfl hs j (digitBlock rz ry) hd i).2 hi
  set Ai := (clA C0 CE1 CE2 X j rz ry i : ℝ) with hAi
  have hdich' : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) < Ai * (1 - X.de C0 Cde) := hdich

  have hn4 := coarse_degree_prefix_sum hs le_rfl j rz ry hd i
  have hc := pairC_le_sum hP.1 i
  have hp2 : 4 / (X.p : ℝ) ^ 2 ≤ X.de C0 Cde / 2 := by
    have hpk := hs.pk
    have hY := hs.Y1
    have hp0 : (0 : ℝ) < X.p := by have := hs.p5; exact_mod_cast (show 0 < X.p by omega)
    have hY2 : (1 : ℝ) ≤ X.Y ^ 2 := one_le_pow₀ hY
    have h1 : X.k ^ 2 ≤ (X.p : ℝ) := le_trans (by nlinarith [mul_le_mul_of_nonneg_left hY2 (sq_nonneg X.k)]) hpk
    have h2 : X.k ^ 4 ≤ (X.p : ℝ) ^ 2 := by nlinarith
    have h3 : 40 / X.k ≤ X.de C0 Cde := by
      refine le_trans ?_ hLK
      rw [div_le_div_iff_of_pos_right hk]
      nlinarith
    have h4 : 4 / (X.p : ℝ) ^ 2 ≤ 4 / X.k ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    have h5 : 4 / X.k ^ 4 ≤ 20 / X.k := by
      rw [div_le_div_iff₀ (by positivity) hk]
      have hk3 : (1 : ℝ) ≤ X.k ^ 3 := one_le_pow₀ (by linarith)
      have e : X.k ^ 4 = X.k * X.k ^ 3 := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hk3 hk.le]
    have h3' : 20 / X.k ≤ X.de C0 Cde / 2 := by
      have e : 20 / X.k = (40 / X.k) / 2 := by ring
      rw [e]
      linarith
    linarith
  have hAi0 : (0 : ℝ) ≤ Ai := Nat.cast_nonneg _
  have hci : ((pairC mu i.val : ℤ) : ℝ) ≤ Ai * (1 - X.de C0 Cde / 2) := by
    have e4 : 4 * Ai / (X.p : ℝ) ^ 2 = Ai * (4 / (X.p : ℝ) ^ 2) := by ring
    rw [e4] at hn4
    have := mul_le_mul_of_nonneg_left hp2 hAi0
    linarith
  have hde0 : 0 ≤ X.de C0 Cde := le_trans (by positivity) hLK
  have hcA : ((pairC mu i.val : ℤ) : ℝ) ≤ Ai := by nlinarith

  obtain ⟨hk1, -⟩ := hK i
  have hmax : max ((pairC mu i.val : ℤ) : ℝ) (Ai) = Ai := max_eq_right hcA
  rw [hmax] at hk1
  obtain ⟨-, -, -, -, -, -, t7, -⟩ := pair_top hP.1 i
  have h0 : ((0 : Fin X.m) : ℕ) = 0 := by simp
  have hrho : pairRho mu i.val ≤ pairC mu i.val := by
    unfold pairRho
    rw [finPos_eq (2 * segS X.TT j + 1) (2 * i.val + 2) (by omega)]
    exact t7 0 h0
  have hrhoR : ((pairRho mu i.val : ℤ) : ℝ) ≤ ((pairC mu i.val : ℤ) : ℝ) := by exact_mod_cast hrho
  have hpos : (0 : ℝ) ≤ 4 * ((Ai : ℝ) + X.m) / (X.p : ℝ) ^ 2 := by positivity
  have hO : ((pairO mu (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) ≤ ((pairC mu i.val : ℤ) : ℝ) + X.La C0 * Ai / X.k := by
    rw [hkk]
    have : ((pairO mu (clA C0 CE1 CE2 X j rz ry) i - pairRho mu i.val : ℤ) : ℝ) =
        ((pairO mu (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) - ((pairRho mu i.val : ℤ) : ℝ) := by push_cast; ring
    have key := hk1
    push_cast at key
    simp only [hAi] at key hpos hrhoR ⊢
    linarith
  refine ⟨?_, hO⟩
  have hLk : X.La C0 / X.k ≤ X.de C0 Cde / 2 := by
    have : X.La C0 / X.k ≤ 40 * X.N1 * X.La C0 / X.k / 2 := by
      rw [div_div, div_le_div_iff₀ hk (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (le_trans zero_le_one hLa1) hk.le) (by linarith : (0:ℝ) ≤ 40 * X.N1 - 2)]
    linarith
  have hfin : ((pairO mu (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) ≤ Ai := by
    have e : X.La C0 * Ai / X.k = Ai * (X.La C0 / X.k) := by ring
    rw [e] at hO
    have := mul_le_mul_of_nonneg_left hLk hAi0
    nlinarith
  rw [hAi] at hfin
  have hfin' : ((pairO mu (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) ≤ (((clA C0 CE1 CE2 X j rz ry i : ℕ) : ℤ) : ℝ) := by
    push_cast; exact hfin
  exact_mod_cast hfin'
end Formalism.MainNotions.ColumnSystems.Pf
