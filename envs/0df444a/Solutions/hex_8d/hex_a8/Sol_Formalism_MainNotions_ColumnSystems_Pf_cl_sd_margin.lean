-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cl_sd_margin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:37.257128+00:00
-- url     : https://prove2.me/submissions/fe8af5cd-4141-40a2-af82-4afbefab24c4

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_28.hex_49.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_sd_step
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


section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
section Data
variable {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ)
end Data
private theorem one_sub_div_pow_mul_sd_le_sd_sub (A0 M : ℕ) (hA : 0 < A0) (hM : M ≤ A0) (m : ℕ) :
    (1 - (M : ℝ) / (A0 : ℝ)) ^ m * (sd m A0 : ℝ) ≤ (sd m (A0 - M) : ℝ) := by
  have hA' : (0 : ℝ) < A0 := by exact_mod_cast hA
  have hq1 : (M : ℝ) / (A0 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hA']; simpa using (show (M : ℝ) ≤ A0 by exact_mod_cast hM)
  have hq0 : (0 : ℝ) ≤ 1 - (M : ℝ) / (A0 : ℝ) := by linarith
  have hcast : ((A0 - M : ℕ) : ℝ) = (A0 : ℝ) - M := by rw [Nat.cast_sub hM]
  have hqA : (M : ℝ) / A0 * A0 = M := div_mul_cancel₀ _ hA'.ne'
  induction m with
  | zero => simp [sd]
  | succ n ih =>
    have hs := cl_sd_step A0 n
    have hs' := cl_sd_step (A0 - M) n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hn
    have key : (1 - (M : ℝ) / A0) * ((A0 : ℝ) + ((n : ℝ) + 1)) ≤ ((A0 - M : ℕ) : ℝ) + ((n : ℝ) + 1) := by
      rw [hcast]
      have e : (1 - (M : ℝ) / A0) * ((A0 : ℝ) + ((n : ℝ) + 1)) =
          (A0 : ℝ) + ((n : ℝ) + 1) - (M : ℝ) / A0 * A0 - (M : ℝ) / A0 * ((n : ℝ) + 1) := by ring
      have h0 : 0 ≤ (M : ℝ) / A0 * ((n : ℝ) + 1) := by positivity
      rw [e, hqA]; linarith
    calc (1 - (M : ℝ) / A0) ^ (n + 1) * (sd (n + 1) A0 : ℝ) * ((n : ℝ) + 1)
        = ((1 - (M : ℝ) / A0) * ((A0 : ℝ) + ((n : ℝ) + 1))) * ((1 - (M : ℝ) / A0) ^ n * (sd n A0 : ℝ)) := by
          rw [mul_assoc, ← hs]; ring
      _ ≤ (((A0 - M : ℕ) : ℝ) + ((n : ℝ) + 1)) * (sd n (A0 - M) : ℝ) :=
          mul_le_mul key ih (mul_nonneg (pow_nonneg hq0 _) (Nat.cast_nonneg _)) (by positivity)
      _ = (sd (n + 1) (A0 - M) : ℝ) * ((n : ℝ) + 1) := hs'
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (m A0 M : ℕ) (hA : 0 < A0) (hM : M ≤ A0) :
    (1 - (m : ℝ) * (M : ℝ) / (A0 : ℝ)) * (sd m A0 : ℝ) ≤ (sd m (A0 - M) : ℝ) := by
  have hA' : (0 : ℝ) < A0 := by exact_mod_cast hA
  have h1 := one_sub_div_pow_mul_sd_le_sd_sub A0 M hA hM m
  have hb : 1 - (m : ℝ) * ((M : ℝ) / A0) ≤ (1 - (M : ℝ) / A0) ^ m := by
    have hq1 : (M : ℝ) / (A0 : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hA']; simpa using (show (M : ℝ) ≤ A0 by exact_mod_cast hM)
    have h2 : (-2 : ℝ) ≤ -((M : ℝ) / A0) := by linarith
    have h3 := one_add_mul_le_pow h2 m
    have e1 : (1 : ℝ) + (m : ℝ) * -((M : ℝ) / A0) = 1 - (m : ℝ) * ((M : ℝ) / A0) := by ring
    have e2 : (1 : ℝ) + -((M : ℝ) / A0) = 1 - (M : ℝ) / A0 := by ring
    rw [e1, e2] at h3; exact h3
  have hs0 : (0 : ℝ) ≤ (sd m A0 : ℝ) := Nat.cast_nonneg _
  calc (1 - (m : ℝ) * (M : ℝ) / (A0 : ℝ)) * (sd m A0 : ℝ) = (1 - (m : ℝ) * ((M : ℝ) / A0)) * (sd m A0 : ℝ) := by
        ring
    _ ≤ (1 - (M : ℝ) / A0) ^ m * (sd m A0 : ℝ) := mul_le_mul_of_nonneg_right hb hs0
    _ ≤ _ := h1
end Formalism.MainNotions.ColumnSystems.Pf
