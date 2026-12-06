-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.numeric_bounds_constants_pow_twelve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:43:43.307477+00:00
-- url     : https://prove2.me/submissions/55046747-8fb8-412b-946a-2c5a95489159

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.Survey.NumericBoundConstants
theorem _root_.solution (f m r n Z C : ℝ) (hf : 1 ≤ f) (hm : 1 ≤ m) (hr : 1 ≤ r) (hn0 : 0 ≤ n) (hm4 : m ^ 4 ≤ f) (hZ : f * r ≤ Z)
    (hZ0 : 1000 ≤ Z) (hC : 1 ≤ C) (hn : n ≤ C * Z ^ 4) :
    16200 * Real.pi * n * m ^ 4 * (2 * f * m) ^ 4 ≤ C * Z ^ 12 ∧
    (2 * f * m) ^ 4 * n + 2 * (2 * f * m) ^ 3 ≤ C * Z ^ 12 ∧ r * (2 * f * m) ^ 3 ≤ C * Z ^ 12 := by
  have hfZ : f ≤ Z := le_trans (le_mul_of_one_le_right (by linarith) hr) hZ
  have hrZ : r ≤ Z := le_trans (le_mul_of_one_le_left (by linarith) hf) hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hm4Z : m ^ 4 ≤ Z := hm4.trans hfZ
  have a4 : (2 * f * m) ^ 4 ≤ 16 * Z ^ 5 := by
    calc (2 * f * m) ^ 4 = 16 * (f ^ 4 * m ^ 4) := by ring
      _ ≤ 16 * (Z ^ 4 * Z) := by gcongr
      _ = 16 * Z ^ 5 := by ring
  have a3 : (2 * f * m) ^ 3 ≤ 16 * Z ^ 5 :=
    (pow_le_pow_right₀ (by nlinarith) (by norm_num)).trans a4
  have hZ2 : 1100000 ≤ Z ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hZ0 3)
  have hZ2' : 1000000 ≤ Z ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hZ0 2)
  have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hpi0 := Real.pi_pos.le
  have hCZ : Z ^ 9 ≤ C * Z ^ 9 := le_mul_of_one_le_left (by positivity) hC
  have h59 : Z ^ 5 ≤ Z ^ 9 := pow_le_pow_right₀ hZ1 (by norm_num)
  have h69 : Z ^ 6 ≤ Z ^ 9 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hbig : 1100000 * (C * Z ^ 9) ≤ C * Z ^ 12 := by
    calc 1100000 * (C * Z ^ 9) ≤ Z ^ 3 * (C * Z ^ 9) := by gcongr
      _ = _ := by ring
  have h9 : 0 ≤ C * Z ^ 9 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 16200 * Real.pi * n * m ^ 4 * (2 * f * m) ^ 4 ≤ 16200 * 3.15 * (C * Z ^ 4) * Z * (16 * Z ^ 5) := by gcongr
      _ = 816480 * (C * Z ^ 10) := by ring
      _ ≤ Z ^ 2 * (C * Z ^ 10) := by gcongr; linarith
      _ = _ := by ring
  · have : (2 * f * m) ^ 4 * n ≤ 16 * (C * Z ^ 9) := by
      calc (2 * f * m) ^ 4 * n ≤ 16 * Z ^ 5 * (C * Z ^ 4) := by gcongr
        _ = _ := by ring
    linarith
  · have : r * (2 * f * m) ^ 3 ≤ 16 * Z ^ 6 := by
      calc r * (2 * f * m) ^ 3 ≤ Z * (16 * Z ^ 5) := by gcongr
        _ = _ := by ring
    linarith
end GlobalTheory.Survey.NumericBoundConstants
