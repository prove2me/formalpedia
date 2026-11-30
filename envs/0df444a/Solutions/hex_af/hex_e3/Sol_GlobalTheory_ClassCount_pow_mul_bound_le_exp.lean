-- Prove2me | solution 1 for GlobalTheory.ClassCount.pow_mul_bound_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:44.704545+00:00
-- url     : https://prove2.me/submissions/43ea05a9-c16d-493f-9fe4-528dd706aeaa

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
namespace GlobalTheory.ClassCount
theorem _root_.solution (f r : ℕ) {d ℓ M : ℝ} (hf : 16 ≤ f) (hℓ : 2 ≤ ℓ) (hd0 : 0 ≤ d)
    (hd : Real.log d ≤ 4 * f * ℓ) (hr : Real.log r ≤ ℓ) (hfℓ : Real.log f ≤ 2 * ℓ) (hM0 : 0 ≤ M)
    (hM : Real.log M ≤ 30 * ℓ) :
    M ^ (2 * f * r ^ 2) *
      ((1 + 2 * max 1 ((2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f))) ^ (2 * f * r ^ 2) *
        (r * max 1 ((2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f))) ^ (2 * f * r ^ 2)) ≤
      Real.exp (20 * (f * r * ℓ) ^ 2) := by
  set B : ℝ := max 1 ((2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f)) with hB
  have hf' : (16 : ℝ) ≤ f := by exact_mod_cast hf
  have e : ∀ {x y : ℝ}, Real.log x ≤ y → x ≤ Real.exp y := fun h =>
    (Real.le_exp_log _).trans (Real.exp_le_exp.2 h)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBe : B ≤ Real.exp (12 * ℓ + 8 * f * ℓ) := by
    refine max_le (Real.one_le_exp (by positivity)) ?_
    calc (2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f) = 4 * ((f : ℝ) ^ 3 * r ^ 4 * d ^ 2) := by
          field_simp
          ring
      _ ≤ f * ((f : ℝ) ^ 3 * r ^ 4 * d ^ 2) := by gcongr; linarith
      _ = (f : ℝ) ^ 4 * r ^ 4 * d ^ 2 := by ring
      _ ≤ Real.exp (2 * ℓ) ^ 4 * Real.exp ℓ ^ 4 * Real.exp (4 * f * ℓ) ^ 2 := by
          gcongr
          exacts [e hfℓ, e hr, e hd]
      _ = _ := by
          simp only [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have h3 : 1 + 2 * B ≤ Real.exp ℓ * B := by
    nlinarith [Real.add_one_le_exp ℓ]
  rw [← mul_pow, ← mul_pow]
  calc (M * ((1 + 2 * B) * (r * B))) ^ (2 * f * r ^ 2)
      ≤ (Real.exp (30 * ℓ) * ((Real.exp ℓ * Real.exp (12 * ℓ + 8 * f * ℓ)) *
          (Real.exp ℓ * Real.exp (12 * ℓ + 8 * f * ℓ)))) ^ (2 * f * r ^ 2) := by
        gcongr
        · exact e hM
        · exact h3.trans (by gcongr)
        · exact e hr
    _ = Real.exp ((2 * f * r ^ 2 * ℓ) * (56 + 16 * f)) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp ((2 * f * r ^ 2 * ℓ) * (10 * f * ℓ)) := by
        gcongr
        nlinarith
    _ = _ := by congr 1; ring
end GlobalTheory.ClassCount
