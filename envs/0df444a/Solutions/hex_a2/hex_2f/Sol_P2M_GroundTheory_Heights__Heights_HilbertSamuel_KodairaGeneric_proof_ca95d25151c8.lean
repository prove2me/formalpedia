-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaGeneric_proof_ca95d25151c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:48.572824+00:00
-- url     : https://prove2.me/submissions/9cdfce86-4c87-4b93-a3ca-5e4b8623e27a

import Mathlib
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_d4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneSectionBound
import Definitions.hex_2b.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaGeneric
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace KodairaGeneric
theorem _root_.solution (hR : NefSectionGrowth.Statement) (hE : HyperplaneSectionBound.Statement) :
    KodairaGeneric.Statement := by
  intro K _ ι _ Ω _ _ y D a hD hV hB hN hg
  obtain ⟨C₁, h₁⟩ := hR K ι Ω y D a hD hV hB hN
  obtain ⟨C₂, h₂⟩ := hE K ι Ω y D a hD hV hB
  set G : ℝ := (genDeg (mCoordIdeal y) D a : ℝ) / (D.factorial : ℝ) with hGdef
  have hG : 0 < G := div_pos (by exact_mod_cast hg) (by exact_mod_cast D.factorial_pos)
  obtain ⟨n, hn₁, hn₂, hn₃, hn₄⟩ := (h₁.and (h₂.and ((tendsto_natCast_atTop_atTop.eventually_gt_atTop ((|C₁| + |C₂|) / G)).and
    (eventually_ge_atTop (1 : ℕ))))).exists
  set f : ℝ := (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a) 1) : ℝ)
  set g : ℝ := (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a - 1) 1) : ℝ)
  have hlow : (genDeg (mCoordIdeal y) D a : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) - C₁ * (n : ℝ) ^ (D - 1) ≤ f := by
    have := (abs_le.mp hn₁).1; linarith
  have hpow : (n : ℝ) ^ D = (n : ℝ) * (n : ℝ) ^ (D - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq : 0 < (n : ℝ) ^ (D - 1) := pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hnG : |C₁| + |C₂| < G * n := by rw [div_lt_iff₀ hG] at hn₃; linarith
  have hmain : (|C₁| + |C₂|) * (n : ℝ) ^ (D - 1) < G * n * (n : ℝ) ^ (D - 1) :=
    mul_lt_mul_of_pos_right hnG hq
  have hGn : (genDeg (mCoordIdeal y) D a : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) =
      G * n * (n : ℝ) ^ (D - 1) := by
    rw [hGdef, hpow]; ring
  have hC : (C₁ + C₂) * (n : ℝ) ^ (D - 1) ≤ (|C₁| + |C₂|) * (n : ℝ) ^ (D - 1) :=
    mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) (le_abs_self _)) hq.le
  have hgpos : 0 < g := by nlinarith
  have hne : chartLatQ y ((n : ℤ) • a - 1) 1 ≠ ⊥ := by
    intro hbot
    have h0' : Module.finrank ℚ (chartLatQ y ((n : ℤ) • a - 1) 1) = 0 := by
      rw [hbot]; exact finrank_bot ℚ Ω
    have h0 : g = 0 := by simp only [g, h0', Nat.cast_zero]
    linarith
  obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨n, e, hn₄, he0, he⟩
end KodairaGeneric
end GroundTheory.Heights₂.Heights.HilbertSamuel
