-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.numeric_setting_with_gap_satisfiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:09.060172+00:00
-- url     : https://prove2.me/submissions/bc1eb5e6-4d5e-46ca-bf51-238f5711d3c5

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Theorems.hex_0c.hex_2b.Thm_Formalism_MainNotions_S_Inh_lambda_numeric_setting_eq
import Theorems.hex_5c.hex_9a.Thm_Formalism_MainNotions_S_Inh_gap_scale_numeric_setting_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8e.hex_2e.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_eq
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_73.hex_6d.Thm_Formalism_QuantumDeterminants_GBasic_sig_mid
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Formalism.MainNotions.CayleySignature
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (he : Even k) (C : ℝ) :
    ∃ z c u v b, RealPlaceNumericalSetting k r z c u v b ∧ GapC C k r b := by
  have hG := gap_scale_numeric_setting_pos k r C
  obtain ⟨q, hq⟩ := he
  have hgap : ∀ (j : Fin (2 * r + 2)) (hj : j.val + 1 < 2 * r + 2),
      evenlySpacedLowParameter k r C ⟨j.val + 1, hj⟩ - evenlySpacedLowParameter k r C j = (gapScaleForNumericSetting k r C : ℝ) := by
    intro j hj; unfold evenlySpacedLowParameter; push_cast; ring
  have hGc : (gapScaleForNumericSetting k r C : ℝ) = (⌈|C| * (rk48 k r : ℝ) ^ 3⌉₊ : ℝ) +
      2 * ((rk48 k r + (2 * r + 2) * thresholdForNumericSetting k r : ℕ) : ℝ) ^ 3 + (thresholdForNumericSetting k r : ℝ) + 4 := by
    unfold gapScaleForNumericSetting; push_cast; ring
  have hceil : |C| * (rk48 k r : ℝ) ^ 3 ≤ (⌈|C| * (rk48 k r : ℝ) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hceil0 : (0 : ℝ) ≤ (⌈|C| * (rk48 k r : ℝ) ^ 3⌉₊ : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ 2 * ((rk48 k r + (2 * r + 2) * thresholdForNumericSetting k r : ℕ) : ℝ) ^ 3 := by positivity
  have ht0 : (0 : ℝ) ≤ (thresholdForNumericSetting k r : ℝ) := Nat.cast_nonneg _
  refine ⟨bvec (wI k r (Fin.last k)), fun _ => 1, halfIntegerHighParameter k, integerHighParameter k, evenlySpacedLowParameter k r C,
    ⟨hk, ⟨q, hq⟩, ?_, ?_, fun _ => one_ne_zero, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  ·
    intro i hi
    unfold bvec wI
    rw [Pi.single_apply, if_neg]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  ·
    unfold Tz
    rw [herm_bvec, Hpk_eq, if_pos, sgn, if_pos]
    · norm_num
    · simp [wI]
    · rw [sig_mid] <;> simp [wI]
  ·
    intro a b hab
    have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
    unfold halfIntegerHighParameter; linarith
  · intro a
    refine ⟨(q : ℤ) - a.val + 1, ?_⟩
    have hkq : (k : ℝ) = (q : ℝ) + q := by exact_mod_cast hq
    unfold halfIntegerHighParameter; push_cast; linear_combination (1 / 2 : ℝ) * hkq
  ·
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    have hi := i.isLt
    rw [lambda_numeric_setting_eq, lambda_numeric_setting_eq]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2 h2
    · push_cast; linarith
    · omega
    · have e : i.val + 1 - (k - 1) = 0 := by omega
      rw [e]
      have : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : i.val < k)
      simp only [Nat.cast_zero, zero_mul, neg_zero]; linarith
    · have e : i.val + 1 - (k - 1) = (i.val - (k - 1)) + 1 := by omega
      rw [e]; push_cast
      have : (((i.val - (k - 1) : ℕ) : ℝ) + 1) * (gapScaleForNumericSetting k r C : ℝ) =
        ((i.val - (k - 1) : ℕ) : ℝ) * (gapScaleForNumericSetting k r C : ℝ) + (gapScaleForNumericSetting k r C : ℝ) := by ring
      linarith
  · intro a
    have hn : (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 = ((r + q : ℕ) : ℝ) := by rw [hq]; push_cast; ring
    rw [lambda_numeric_setting_eq, hn]
    split_ifs with h
    · refine ⟨(k : ℤ) - a.val - (r + q : ℕ), ?_⟩; push_cast; ring
    · refine ⟨-(((a.val - (k - 1) : ℕ) : ℤ) * (gapScaleForNumericSetting k r C : ℤ)) - (r + q : ℕ), ?_⟩; push_cast; ring
  ·
    intro i
    unfold halfIntegerHighParameter integerHighParameter
    refine ⟨by simp only []; linarith, by simp only []; push_cast; linarith⟩
  · intro h
    unfold halfIntegerHighParameter evenlySpacedLowParameter
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
    simp only [this]
    push_cast; linarith
  ·
    intro i s
    rw [lambda_numeric_setting_eq]
    unfold halfIntegerHighParameter
    split_ifs with h
    · refine ⟨(s.val : ℤ) - i.val, ?_⟩; push_cast; ring
    · refine ⟨(k : ℤ) - i.val + ((s.val - (k - 1) : ℕ) : ℤ) * (gapScaleForNumericSetting k r C : ℤ), ?_⟩; push_cast; ring
  ·
    refine ⟨thresholdForNumericSetting k r, ⟨rk48 k r + 900, by unfold thresholdForNumericSetting; ring⟩, by unfold thresholdForNumericSetting; omega, by unfold thresholdForNumericSetting; omega, ?_⟩
    intro j hj
    rw [hgap j hj, hGc]; linarith
  · intro j hj
    rw [hgap j hj, hGc]
    have : C * (rk48 k r : ℝ) ^ 3 ≤ |C| * (rk48 k r : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    linarith
end Formalism.MainNotions.S.Inh
