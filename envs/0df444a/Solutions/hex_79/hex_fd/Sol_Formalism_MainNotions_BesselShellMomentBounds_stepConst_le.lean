-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.stepConst_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:57.343138+00:00
-- url     : https://prove2.me/submissions/48bfc885-df04-4435-b46d-debd031910bd

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (b ka T n Ch CA CQ C2 : ℝ) (r : ℕ) (hb : 2 ≤ b) (hn1 : 1 ≤ n) (hn : n ≤ b) (hka : 0 < ka)
    (hkab : ka ≤ b ^ Ch) (hT0 : 0 ≤ T) (hT : T ≤ b ^ (Ch * ((2 * r + 2 : ℕ) : ℝ))) (hCA : 0 ≤ CA) (hCQ : 1 ≤ CQ)
    (hC2 : 1 + 2 * |Ch| + CA + 3 * (Real.logb 2 CQ + 2) ≤ 2 * C2) :
    n * (T * ka ^ (2 * r) * b ^ CA) * n * (CQ * n * b) ^ (2 * (2 * r + 2) + 1) ≤
      (b ^ (C2 * ((2 * r + 2 : ℕ) : ℝ)) * (1 + 1 / ka) ^ (2 * r + 2)) ^ 2 := by
  have hb0 : (0:ℝ) < b := by linarith
  have hb1 : (1:ℝ) ≤ b := by linarith
  have hL : 0 ≤ Real.logb 2 CQ := Real.logb_nonneg one_lt_two hCQ
  have hCQb : CQ ≤ b ^ Real.logb 2 CQ := by
    calc CQ = (2:ℝ) ^ Real.logb 2 CQ := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ b ^ Real.logb 2 CQ := Real.rpow_le_rpow (by norm_num) hb hL
  set L := Real.logb 2 CQ with hLdef
  set m : ℕ := 2 * r + 2 with hm
  have hm2 : (2:ℝ) ≤ (m:ℝ) := by
    rw [hm]
    push_cast
    linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hT' : T ≤ b ^ (|Ch| * (m:ℝ)) :=
    hT.trans (Real.rpow_le_rpow_of_exponent_le hb1
      (mul_le_mul_of_nonneg_right (le_abs_self Ch) (Nat.cast_nonneg _)))
  have hka2 : ka ^ (2 * r) ≤ b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) := by
    calc ka ^ (2 * r) ≤ (b ^ Ch) ^ (2 * r) := pow_le_pow_left₀ hka.le hkab _
      _ = b ^ (Ch * ((2 * r : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      _ ≤ b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hb1
          (mul_le_mul_of_nonneg_right (le_abs_self Ch) (Nat.cast_nonneg _))
  have hQ0 : 0 ≤ CQ * n * b := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hb0.le
  have hQ : CQ * n * b ≤ b ^ (L + 2) := by
    rw [Real.rpow_add hb0, Real.rpow_two]
    calc CQ * n * b ≤ b ^ L * b * b :=
          mul_le_mul (mul_le_mul hCQb hn (by linarith) (Real.rpow_nonneg hb0.le _)) le_rfl hb0.le
            (mul_nonneg (Real.rpow_nonneg hb0.le _) hb0.le)
      _ = b ^ L * b ^ 2 := by ring
  have hQ' : (CQ * n * b) ^ (2 * m + 1) ≤ b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := by
    calc (CQ * n * b) ^ (2 * m + 1) ≤ (b ^ (L + 2)) ^ (2 * m + 1) := pow_le_pow_left₀ hQ0 hQ _
      _ = b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have p1 : 0 ≤ b ^ (|Ch| * (m:ℝ)) := Real.rpow_nonneg hb0.le _
  have p2 : 0 ≤ b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) := Real.rpow_nonneg hb0.le _
  have p3 : 0 ≤ b ^ CA := Real.rpow_nonneg hb0.le _
  have p4 : 0 ≤ b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := Real.rpow_nonneg hb0.le _
  have A2 : T * ka ^ (2 * r) * b ^ CA ≤ b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA :=
    mul_le_mul (mul_le_mul hT' hka2 (pow_nonneg hka.le _) p1) le_rfl p3 (mul_nonneg p1 p2)
  have A2n : 0 ≤ T * ka ^ (2 * r) * b ^ CA := mul_nonneg (mul_nonneg hT0 (pow_nonneg hka.le _)) p3
  have h12 : n * (T * ka ^ (2 * r) * b ^ CA) ≤
      b * (b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA) := mul_le_mul hn A2 A2n hb0.le
  have h123 : n * (T * ka ^ (2 * r) * b ^ CA) * n ≤
      b * (b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA) * b :=
    mul_le_mul h12 hn (by linarith) (mul_nonneg hb0.le (mul_nonneg (mul_nonneg p1 p2) p3))
  have h1234 : n * (T * ka ^ (2 * r) * b ^ CA) * n * (CQ * n * b) ^ (2 * m + 1) ≤
      b * (b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA) * b *
        b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) :=
    mul_le_mul h123 hQ' (pow_nonneg hQ0 _)
      (mul_nonneg (mul_nonneg hb0.le (mul_nonneg (mul_nonneg p1 p2) p3)) hb0.le)
  have hE : b ^ (1 + |Ch| * (m:ℝ) + |Ch| * ((2 * r : ℕ) : ℝ) + CA + 1 + (L + 2) * ((2 * m + 1 : ℕ) : ℝ)) =
      b * (b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA) * b *
        b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := by
    simp only [Real.rpow_add hb0, Real.rpow_one]
    ring
  have e1 : ((2 * r : ℕ) : ℝ) = (m:ℝ) - 2 := by
    rw [hm]
    push_cast
    ring
  have e2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m:ℝ) + 1 := by
    push_cast
    ring
  have hC2m := mul_le_mul_of_nonneg_right hC2 (show (0:ℝ) ≤ (m:ℝ) by linarith)
  have hExp : 1 + |Ch| * (m:ℝ) + |Ch| * ((2 * r : ℕ) : ℝ) + CA + 1 + (L + 2) * ((2 * m + 1 : ℕ) : ℝ) ≤
      2 * C2 * (m:ℝ) := by
    rw [e1, e2]
    nlinarith [hC2m, abs_nonneg Ch, mul_nonneg hCA (show (0:ℝ) ≤ (m:ℝ) - 1 by linarith),
      mul_nonneg (show (0:ℝ) ≤ L + 2 by linarith) (show (0:ℝ) ≤ (m:ℝ) - 1 by linarith)]
  have hk1 : (1:ℝ) ≤ 1 + 1 / ka := by
    have := one_div_pos.mpr hka
    linarith
  calc n * (T * ka ^ (2 * r) * b ^ CA) * n * (CQ * n * b) ^ (2 * m + 1)
      ≤ b * (b ^ (|Ch| * (m:ℝ)) * b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) * b ^ CA) * b *
        b ^ ((L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := h1234
    _ = b ^ (1 + |Ch| * (m:ℝ) + |Ch| * ((2 * r : ℕ) : ℝ) + CA + 1 + (L + 2) * ((2 * m + 1 : ℕ) : ℝ)) := hE.symm
    _ ≤ b ^ (2 * C2 * (m:ℝ)) := Real.rpow_le_rpow_of_exponent_le hb1 hExp
    _ = (b ^ (C2 * (m:ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 1
        push_cast
        ring
    _ ≤ (b ^ (C2 * (m:ℝ))) ^ 2 * ((1 + 1 / ka) ^ m) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hk1))
    _ = (b ^ (C2 * (m:ℝ)) * (1 + 1 / ka) ^ m) ^ 2 := by ring
end Formalism.MainNotions.BesselShellMomentBounds
