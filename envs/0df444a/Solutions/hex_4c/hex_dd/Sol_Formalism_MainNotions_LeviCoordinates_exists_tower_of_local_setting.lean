-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.exists_tower_of_local_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:49:41.596114+00:00
-- url     : https://prove2.me/submissions/67f809c7-0fdf-4125-9b8c-1ca2fcb3fa19

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Theorems.hex_72.hex_0b.Thm_Formalism_MainNotions_LeviCoordinates_localRank_eq_r
import Theorems.hex_06.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_tower_hyp_of_integer_params
import Theorems.hex_04.hex_95.Thm_Formalism_MainNotions_LeviCoordinates_localParam_shift_v
import Theorems.hex_a5.hex_72.Thm_Formalism_MainNotions_LeviCoordinates_localParam_shift_b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : D7) (X : ThetaX D) (z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (c : Fin D.R.rS → ℂ)
    (u : Fin D.R.k → ℝ) (v : Fin (D.R.k - 1) → ℝ) (b : Fin (2 * D.R.rS + 2) → ℝ)
    (hS : RealPlaceNumericalSetting D.R.k D.R.rS z c u v b) :
    ∃ P : TPar D, Hyp3 X P ∧ ∀ τ, towerParamU P τ = u ∧ towerParamV P τ = v ∧ towerParamB P τ = b := by
  obtain ⟨hk1, hke, hW, hT0, hc, hu, hl, hI, -, hGB⟩ := hS
  obtain ⟨K, hK⟩ := hke
  have hkR : (D.R.k : ℝ) = 2 * (K : ℝ) := by
    rw [hK]
    push_cast
    ring
  choose mu hmu using hu.2
  choose ml hml using hl.2
  have hL : ∀ s, lam48 D.R.k D.R.rS v b s = ((ml s : ℤ) : ℝ) + (D.R.rS : ℝ) + (K : ℝ) := by
    intro s
    have e := hml s
    push_cast at e
    linarith
  obtain ⟨uZ, huZ⟩ : ∃ uZ : Fin D.R.k → ℤ, ∀ i, u i = ((uZ i : ℤ) : ℝ) + 1 / 2 := by
    refine ⟨fun i => mu i + K - 1, fun i => ?_⟩
    have e := hmu i
    push_cast
    linarith
  obtain ⟨vZ, hvZ⟩ : ∃ vZ : Fin (D.R.k - 1) → ℤ, ∀ i, v i = ((vZ i : ℤ) : ℝ) := by
    refine ⟨fun i => ml ⟨i.1, by omega⟩ + D.R.rS + K, fun i => ?_⟩
    rw [← localParam_shift_v D.R.k D.R.rS v b i (by omega), hL]
    push_cast
    ring
  obtain ⟨bN, hbN⟩ : ∃ bN : ℕ → ℤ, ∀ n (h : n < 2 * D.R.rS + 2), b ⟨n, h⟩ = ((bN n : ℤ) : ℝ) := by
    refine ⟨fun n => if h : n < 2 * D.R.rS + 2 then -(ml ⟨D.R.k - 1 + n, by omega⟩ + D.R.rS + K) else 0,
      fun n h => ?_⟩
    have e := localParam_shift_b D.R.k D.R.rS v b ⟨n, h⟩ (by show D.R.k - 1 + n < 2 * D.R.rS + D.R.k + 1; omega)
    rw [hL] at e
    simp only [dif_pos h]
    push_cast
    linarith
  obtain ⟨t, ht1, ht2, ht3, hgap⟩ := hGB
  rw [localRank_eq_r D] at ht2 ht3
  have hmN := two_rS_add_two_eq_m D
  have huv : ∀ i : Fin (D.R.k - 1), vZ i ≤ uZ ⟨i.1, by omega⟩ ∧ uZ ⟨i.1 + 1, by omega⟩ < vZ i := by
    intro i
    obtain ⟨e1, e2⟩ := hI.1 i
    rw [hvZ, huZ] at e1
    rw [hvZ, huZ] at e2
    constructor
    · have c : ((vZ i : ℤ) : ℝ) < ((uZ ⟨i.1, by omega⟩ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact Int.lt_add_one_iff.mp (Int.cast_lt.mp c)
    · have c : ((uZ ⟨i.1 + 1, by omega⟩ : ℤ) : ℝ) < ((vZ i : ℤ) : ℝ) := by linarith
      exact Int.cast_lt.mp c
  have hub : ∀ i, -bN 0 ≤ uZ i := by
    intro i
    have hk0 : 0 < D.R.k := by omega
    have e1 := hI.2 hk0
    have e2 : u ⟨D.R.k - 1, by omega⟩ ≤ u i :=
      hu.1.antitone (Fin.le_def.mpr (show i.1 ≤ D.R.k - 1 by omega))
    have e3 := hbN 0 (by omega)
    have e4 := huZ i
    have c : ((-bN 0 : ℤ) : ℝ) < ((uZ i + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp (Int.cast_lt.mp c)
  have hb : ∀ i, i + 1 < D.R.m →
      2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4 ≤ bN (i + 1) - bN i := by
    intro i hi
    have g1 := hgap ⟨i, by omega⟩ (by show i + 1 < 2 * D.R.rS + 2; omega)
    have e1 := hbN (i + 1) (by omega)
    have e2 := hbN i (by omega)
    rw [e1, e2, localRank_eq_r D, hmN] at g1
    have c : ((2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 3 : ℤ) : ℝ) < ((bN (i + 1) - bN i : ℤ) : ℝ) := by
      push_cast at g1 ⊢
      linarith
    have c' := Int.cast_lt.mp c
    linarith
  refine ⟨towerOfIntegers D X t ht1 ht2 uZ vZ bN (2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4),
    tower_hyp_of_integer_params D X t ht1 ht2 ht3 uZ vZ bN huv hub hb, fun τ => ⟨?_, ?_, ?_⟩⟩
  · funext i
    show ((((uZ i : ℤ) : ℚ) + 1 / 2 : ℚ) : ℝ) = u i
    rw [huZ i]
    push_cast
    try ring
  · funext i
    show ((((vZ i : ℤ) : ℚ)) : ℝ) = v i
    rw [hvZ i]
    push_cast
    try rfl
  · funext j
    show ((((bN (Fin.cast (two_rS_add_two_eq_m D) j).1 : ℤ) : ℚ)) : ℝ) = b j
    rw [show b j = ((bN j.1 : ℤ) : ℝ) from hbN j.1 j.isLt]
    push_cast
    try rfl
end Formalism.MainNotions.LeviCoordinates
