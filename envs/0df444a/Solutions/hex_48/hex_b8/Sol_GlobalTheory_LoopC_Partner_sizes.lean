-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:10.084766+00:00
-- url     : https://prove2.me/submissions/00ac5a85-328e-42f2-a83f-9031392cec40

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Theorems.hex_ec.hex_cc.Thm_GlobalTheory_LoopC_Partner_one_le_sizeZ
import Theorems.hex_f8.hex_4c.Thm_GlobalTheory_LoopC_Partner_prod_Gz_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f1.hex_81.Thm_GlobalTheory_LoopC_TermsOver_one_le_sizeZ
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {b C CT : ℝ} (hb : 1 ≤ b) (hC : 2 ≤ C) (hCT : CT ≤ C) (hr : 1 ≤ D.R.rS) {T T' : ℝ} (h1 : 1 ≤ T)
    (h1' : 1 ≤ T') (hT : T ≤ b ^ (CT * D.R.m)) (hT' : T' ≤ b ^ (CT * D.R.m)) (Z : GramM D) :
    1 ≤ HHZ D b C Z ∧ T ^ D.R.f ≤ HHZ D b C Z ∧ ∏ τ, Gz D T T' Z τ ≤ HHZ D b C Z := by
  have hb0 : 0 ≤ b := by linarith
  have hbp : 0 < b := by linarith
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hs := one_le_sizeZ b C Z
  have hs4 : 1 ≤ sizeZ D b C Z ^ 4 := one_le_pow₀ hs
  have hE : HHZ D b C Z = b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m)) * sizeZ D b C Z ^ 4 := by
    unfold HHZ
    rw [← Real.rpow_mul hb0]
  have hE0 : 0 ≤ C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m) := by positivity
  have hbE : 1 ≤ b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m)) := Real.one_le_rpow hb hE0
  refine ⟨?_, ?_, ?_⟩
  · rw [hE]
    exact one_le_mul_of_one_le_of_one_le hbE hs4
  · rw [hE]
    have e1 : T ^ D.R.f ≤ (b ^ (CT * D.R.m)) ^ D.R.f := pow_le_pow_left₀ (by linarith) hT _
    rw [← Real.rpow_mul_natCast hb0] at e1
    have hx : CT * D.R.m * D.R.f ≤ C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m) := by
      have q1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hCT) (by linarith : (0 : ℝ) ≤ D.R.m)) hf
      have q2 : (1 : ℝ) ≤ C * (D.R.m : ℝ) ^ 2 := by nlinarith
      have q3 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C) (by linarith : (0 : ℝ) ≤ D.R.m)) hf)
        (sub_nonneg.2 q2)
      nlinarith
    have e2 := Real.rpow_le_rpow_of_exponent_le hb hx
    calc T ^ D.R.f ≤ b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m)) := e1.trans e2
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hs4
  · have hTT : 1 ≤ T * T' := one_le_mul_of_one_le_of_one_le h1 h1'
    have hB : T * T' ≤ b ^ (CT * D.R.m) * b ^ (CT * D.R.m) :=
      mul_le_mul hT hT' (by linarith) (Real.rpow_nonneg hb0 _)
    have hP := prod_Gz_le (C := C) hb (by linarith) hr hTT hB Z
    have eB : (b ^ (CT * D.R.m) * b ^ (CT * D.R.m) * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f =
        b ^ ((2 * CT * D.R.m + 2 * C * (D.R.m : ℝ) ^ 2) * D.R.f) := by
      rw [← Real.rpow_add hbp, ← Real.rpow_mul_natCast hb0 _ 2, ← Real.rpow_add hbp,
        ← Real.rpow_mul_natCast hb0]
      congr 1
      push_cast
      ring
    rw [eB] at hP
    have hx : (2 * CT * D.R.m + 2 * C * (D.R.m : ℝ) ^ 2) * D.R.f ≤ C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * D.R.m) := by
      have q1 : 2 * CT * D.R.m + 2 * C * (D.R.m : ℝ) ^ 2 ≤ C * (D.R.m : ℝ) ^ 2 * (C * D.R.m) := by
        have r1 := mul_nonneg (sub_nonneg.2 hCT) (by linarith : (0 : ℝ) ≤ D.R.m)
        have r2 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C) (by linarith : (0 : ℝ) ≤ D.R.m))
          (by linarith : (0 : ℝ) ≤ D.R.m - 1)
        have r3 : (4 : ℝ) ≤ C * D.R.m := by nlinarith
        have r4 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C) (sq_nonneg (D.R.m : ℝ))) (sub_nonneg.2 r3)
        nlinarith
      have := mul_le_mul_of_nonneg_right q1 hf
      linarith
    have e2 := Real.rpow_le_rpow_of_exponent_le hb hx
    have hs2 : sizeZ D b C Z ^ 2 ≤ sizeZ D b C Z ^ 4 := pow_le_pow_right₀ hs (by norm_num)
    rw [hE]
    exact hP.trans (mul_le_mul e2 hs2 (sq_nonneg _) (by linarith))
end GlobalTheory.LoopC.Partner
