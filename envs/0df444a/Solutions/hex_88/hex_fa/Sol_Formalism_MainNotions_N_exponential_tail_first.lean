-- Prove2me | solution 1 for Formalism.MainNotions.N.exponential_tail_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:42.644414+00:00
-- url     : https://prove2.me/submissions/f32d792c-e4c6-4360-82c2-bdec1c98c5cc

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution (x ε f r k : ℝ) (g : ℕ) (hx1 : 1 ≤ x) (hε0 : 0 < ε) (hε1 : ε < 1 / 52)
    (hr0 : 0 ≤ r) (hk1 : 1 ≤ k) (hf : f ≤ 2 * x ^ 3) (hr : r ≤ 2 * x ^ 5)
    (g1 : (k * Real.exp (x ^ ε)) ^ 8 ≤ (g : ℝ)) (g3 : Real.log g ≤ x ^ (ε / 100) * x ^ ε) :
    f * r ^ 5 * Real.log g * (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 64 * x ^ 29 * Real.exp (-(4 * x ^ ε)) := by
  have hx0 : 0 < x := by linarith
  have hxe : 0 ≤ x ^ ε := Real.rpow_nonneg hx0.le ε
  have hE : 0 < Real.exp (x ^ ε) := Real.exp_pos _
  have hE1 : 1 ≤ Real.exp (x ^ ε) := Real.one_le_exp hxe
  have hg8 : Real.exp (8 * x ^ ε) ≤ (g : ℝ) := by
    calc Real.exp (8 * x ^ ε) = Real.exp (x ^ ε) ^ 8 := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ (k * Real.exp (x ^ ε)) ^ 8 := by
          apply pow_le_pow_left₀ hE.le
          nlinarith
      _ ≤ g := g1
  have hg0 : 0 < (g : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hg8
  have hlg : 8 * x ^ ε ≤ Real.log g := by
    have := Real.log_le_log (Real.exp_pos _) hg8
    rwa [Real.log_exp] at this
  have hlg0 : 0 ≤ Real.log g := le_trans (mul_nonneg (by norm_num) hxe) hlg
  have hgpow : (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(4 * x ^ ε)) := by
    rw [Real.rpow_def_of_pos hg0]
    apply Real.exp_le_exp.mpr
    linarith
  have hgpow0 : 0 ≤ (g : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hg0.le _
  have hlgx : Real.log g ≤ x := by
    calc Real.log g ≤ x ^ (ε / 100) * x ^ ε := g3
      _ = x ^ (ε / 100 + ε) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hr5 : r ^ 5 ≤ (2 * x ^ 5) ^ 5 := pow_le_pow_left₀ hr0 hr 5
  have hr50 : 0 ≤ r ^ 5 := pow_nonneg hr0 5
  have hx3 : 0 ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 3)
  have A0 : 0 ≤ 2 * x ^ 3 * (2 * x ^ 5) ^ 5 :=
    mul_nonneg hx3 (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0.le 5)) 5)
  have A1 : f * r ^ 5 ≤ 2 * x ^ 3 * (2 * x ^ 5) ^ 5 := mul_le_mul hf hr5 hr50 hx3
  have A2 : f * r ^ 5 * Real.log g ≤ 2 * x ^ 3 * (2 * x ^ 5) ^ 5 * x := mul_le_mul A1 hlgx hlg0 A0
  have A3 : f * r ^ 5 * Real.log g * (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * x ^ 3 * (2 * x ^ 5) ^ 5 * x * Real.exp (-(4 * x ^ ε)) :=
    mul_le_mul A2 hgpow hgpow0 (mul_nonneg A0 hx0.le)
  calc f * r ^ 5 * Real.log g * (g : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ 2 * x ^ 3 * (2 * x ^ 5) ^ 5 * x * Real.exp (-(4 * x ^ ε)) := A3
    _ = 64 * x ^ 29 * Real.exp (-(4 * x ^ ε)) := by ring
end Formalism.MainNotions.N
