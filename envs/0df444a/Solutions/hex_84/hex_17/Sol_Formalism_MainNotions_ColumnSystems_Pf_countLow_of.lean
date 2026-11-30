-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.countLow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:47.068189+00:00
-- url     : https://prove2.me/submissions/02cf91dd-c15b-4965-a12a-57bd47c3a998

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_e5.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_hockey_low
import Theorems.hex_8d.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_sd_margin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_30.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_half_ratio_le_segment_base_of_std
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_d2.hex_c9.Thm_Formalism_MainNotions_ColumnSystems_Pf_symDim_toNat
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
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X)
    (hT : TailAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hM : MatchAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    CountLowAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hH hc j m hm hmA rz ry hd
  have hs := hstd X hD hH hc
  have hkdef : X.k = (X.m : ℝ) + 1 := rfl
  have hk5 := hs.k5
  have hk0 : 0 < X.k := by linarith
  have hLa1 := hs.La1
  have hLa0 : 0 ≤ X.La C0 := by linarith
  have hm4 : 4 ≤ X.m := by
    have : (4 : ℝ) ≤ (X.m : ℝ) := by rw [hkdef] at hk5; linarith
    exact_mod_cast this

  obtain ⟨A0n, hA0n⟩ : ∃ n : ℕ, (X.seg C0 CE1 CE2 j).A0 X.p = (n : ℤ) := by
    have h1 := hs.half_ratio_le_segment_base_of_std j
    have h2 : (0 : ℝ) < (X.a : ℝ) / (2 * X.Q) := div_pos hs.apos (by have := hs.Q1; linarith)
    have h3 : (0 : ℝ) < ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := lt_of_lt_of_le h2 h1
    have h4 : 0 < (X.seg C0 CE1 CE2 j).A0 X.p := by exact_mod_cast h3
    exact ⟨((X.seg C0 CE1 CE2 j).A0 X.p).toNat, (Int.toNat_of_nonneg h4.le).symm⟩
  have hA0r : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) = (A0n : ℝ) := by rw [hA0n]; simp
  have hA0pos : (0 : ℝ) < (A0n : ℝ) := by
    have h1 := hs.half_ratio_le_segment_base_of_std j
    have h2 : (0 : ℝ) < (X.a : ℝ) / (2 * X.Q) := div_pos hs.apos (by have := hs.Q1; linarith)
    rw [hA0r] at h1
    linarith
  have hA0pos' : 0 < A0n := by exact_mod_cast hA0pos

  have heps : (X.N1 : ℝ) * X.La C0 / X.k ≤ 1 := by
    have h1 := hs.LaK
    have h2 := hs.de6
    have h3 : 0 ≤ (X.N1 : ℝ) * X.La C0 / X.k := by positivity
    have e : 40 * (X.N1 : ℝ) * X.La C0 / X.k = 40 * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
    rw [e] at h1
    linarith
  have hmA' : (⌈m⌉₊ : ℝ) ≤ (A0n : ℝ) * ((X.N1 : ℝ) * X.La C0 / X.k) := by
    rw [hA0r] at hmA
    calc (⌈m⌉₊ : ℝ) ≤ (A0n : ℝ) * X.N1 * X.La C0 / X.k := hmA
      _ = (A0n : ℝ) * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
  have hMle : ⌈m⌉₊ ≤ A0n := by
    have : (⌈m⌉₊ : ℝ) ≤ (A0n : ℝ) := hmA'.trans (by nlinarith)
    exact_mod_cast this
  have hAn : ((X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ)).toNat = A0n - ⌈m⌉₊ := by
    rw [hA0n]; omega
  have hAnr : ((A0n - ⌈m⌉₊ : ℕ) : ℝ) = (A0n : ℝ) - (⌈m⌉₊ : ℝ) := Nat.cast_sub hMle

  have hBdef : (X.seg C0 CE1 CE2 j).bPlus = X.bT (segNext X.TT j) := rfl
  have hB : X.m + 1 ≤ (X.seg C0 CE1 CE2 j).bPlus := by
    have h1 := (hs.winB _ (next_mem X.TT j).1).1
    have h2 := hs.beLe
    have h3 := hs.de6
    have h4 : 0 ≤ 18 * (X.N1 : ℝ) * X.La C0 / X.k := by positivity
    have h5 := hs.kQ le_rfl
    have h6 := hs.Q1
    have h7 : X.k ^ 3 ≤ X.b' := by
      have : X.k ^ 3 * 1 ≤ X.k ^ 3 * X.Q := mul_le_mul_of_nonneg_left h6 (by positivity)
      linarith
    have h8 : 2 * X.k ≤ X.k ^ 3 := by
      have hkk : 25 ≤ X.k * X.k := by nlinarith
      have e3 : X.k ^ 3 = X.k * (X.k * X.k) := by ring
      rw [e3]
      nlinarith
    have h9 : X.b' * (1 / 2) ≤ X.b' * (1 - be X C0) := mul_le_mul_of_nonneg_left (by linarith) hs.bpos.le
    have : (X.m : ℝ) + 1 ≤ (X.bT (segNext X.TT j) : ℝ) := by rw [← hkdef]; linarith
    rw [hBdef]
    exact_mod_cast this
  have h4La : 4 * X.La C0 ≤ (X.m : ℝ) + 1 := by
    have h1 := hs.LaN
    have h2 := hs.N2
    rw [← hkdef]
    nlinarith

  have t2 := cl_hockey_low X.m (X.seg C0 CE1 CE2 j).bPlus (X.La C0) hm4 hB hLa0 h4La
  have t3 := cl_sd_margin X.m A0n ⌈m⌉₊ hA0pos' hMle
  have t1 := hT X hD hH hc j rz ry hd (A0n - ⌈m⌉₊)
    (by rw [hA0r, hAnr]; nlinarith) (by rw [hA0r, hAnr]; have : (0 : ℝ) ≤ (⌈m⌉₊ : ℝ) := Nat.cast_nonneg _; linarith)
  have t0 := hM X hD hH hc j m hm hmA rz ry hd
  rw [hAn] at t0
  have t0' : ((keptPairSum X.p (X.La C0) (r := X.m) (A0n - ⌈m⌉₊) (clA C0 CE1 CE2 X j rz ry)
      (clC C0 CE1 CE2 X j rz ry) : ℚ) : ℝ) *
      ((∑ jp ∈ range (⌊X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / ((X.m : ℝ) + 1)⌋₊ + 1),
        sdXi X.m ((X.seg C0 CE1 CE2 j).bPlus - jp) : ℕ) : ℝ) ≤ ((chainCount C0 CE1 CE2 X j m rz ry : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr t0
    push_cast at this
    push_cast
    exact this

  set Pi : ℕ := ∏ i, symDim (X.m + 1) (clA C0 CE1 CE2 X j rz ry i) * symDim (X.m + 1) (clC C0 CE1 CE2 X j rz ry i) with hPi
  have eMM : ∀ z : ℤ, dimMM (X.m + 1) z (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) = symDim (X.m + 1) z * Pi :=
    fun _ => rfl
  have eB : mmB C0 CE1 CE2 X j rz ry = sd X.m A0n * Pi * sd X.m (X.seg C0 CE1 CE2 j).bPlus := by
    have e1 : mmB C0 CE1 CE2 X j rz ry =
        dimMM (X.m + 1) ((X.seg C0 CE1 CE2 j).A0 X.p) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) *
          symDim (X.m + 1) ((X.seg C0 CE1 CE2 j).bPlus : ℤ) := rfl
    rw [e1, eMM, hA0n, symDim_toNat _ _ (Int.natCast_nonneg _), symDim_toNat _ _ (Int.natCast_nonneg _),
      Int.toNat_natCast, Int.toNat_natCast]
  rw [eMM, symDim_toNat _ _ (Int.natCast_nonneg _), Int.toNat_natCast] at t1
  push_cast at t1
  rw [eB]
  unfold lowFac
  rw [hA0r]
  push_cast
  set a1 : ℝ := 1 - Real.exp (-(X.La C0) / 8) with ha1
  set a2 : ℝ := 1 - Real.exp (-(X.La C0) / 3) with ha2
  have ha1' : 0 ≤ a1 := by
    have : Real.exp (-(X.La C0) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [ha1]; linarith
  have ha2' : 0 ≤ a2 := by
    have : Real.exp (-(X.La C0) / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [ha2]; linarith
  set KS : ℝ := ((keptPairSum X.p (X.La C0) (r := X.m) (A0n - ⌈m⌉₊) (clA C0 CE1 CE2 X j rz ry)
      (clC C0 CE1 CE2 X j rz ry) : ℚ) : ℝ) with hKS
  set Hr : ℝ := ((∑ jp ∈ range (⌊X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / ((X.m : ℝ) + 1)⌋₊ + 1),
        sdXi X.m ((X.seg C0 CE1 CE2 j).bPlus - jp) : ℕ) : ℝ) with hHr
  have hP0 : (0 : ℝ) ≤ (Pi : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ) := Nat.cast_nonneg _
  have hx1 : (0 : ℝ) ≤ (sd X.m (A0n - ⌈m⌉₊) : ℝ) := Nat.cast_nonneg _
  have hKS0 : 0 ≤ KS := le_trans (by positivity) t1
  calc a1 * a2 * (1 - (X.m : ℝ) * (⌈m⌉₊ : ℝ) / (A0n : ℝ)) *
        ((sd X.m A0n : ℝ) * (Pi : ℝ) * (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ))
      = (a1 * (Pi : ℝ) * (a2 * (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ))) *
          ((1 - (X.m : ℝ) * (⌈m⌉₊ : ℝ) / (A0n : ℝ)) * (sd X.m A0n : ℝ)) := by ring
    _ ≤ (a1 * (Pi : ℝ) * (a2 * (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ))) * (sd X.m (A0n - ⌈m⌉₊) : ℝ) :=
        mul_le_mul_of_nonneg_left t3 (by positivity)
    _ = (a1 * ((sd X.m (A0n - ⌈m⌉₊) : ℝ) * (Pi : ℝ))) * (a2 * (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ)) := by ring
    _ ≤ KS * (a2 * (sd X.m (X.seg C0 CE1 CE2 j).bPlus : ℝ)) := mul_le_mul_of_nonneg_right t1 (by positivity)
    _ ≤ KS * Hr := mul_le_mul_of_nonneg_left t2 hKS0
    _ ≤ _ := t0'
end Formalism.MainNotions.ColumnSystems.Pf
