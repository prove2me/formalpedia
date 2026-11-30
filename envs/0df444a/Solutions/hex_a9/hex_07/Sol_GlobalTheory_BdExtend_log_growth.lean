-- Prove2me | solution 1 for GlobalTheory.BdExtend.log_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:17:50.566138+00:00
-- url     : https://prove2.me/submissions/8cf335b6-f7c2-4019-ac21-c69e987e90af

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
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
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.BdExtend
theorem _root_.solution (C B ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ r a l : ℝ, Real.exp 1 ≤ r → |a| ≤ C * Real.log r →
    r ≤ B - 2 * l → |a| ≤ K - ε * l := by
  have hC : 0 < |C| + 1 := by positivity
  set t := ε / (2 * (|C| + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : (|C| + 1) * t = ε / 2 := by rw [ht]; field_simp
  refine ⟨ε / 2 * B - (|C| + 1) * (1 + Real.log t), fun r a l hr ha hl => ?_⟩
  have hr1 : 1 ≤ r := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hr
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
  have h1 : Real.log (r * t) ≤ r * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul (by positivity) ht0.ne'] at h1
  have h2 : C * Real.log r ≤ (|C| + 1) * Real.log r :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hlog
  have h3 : (|C| + 1) * Real.log r ≤ (|C| + 1) * (r * t - 1 - Real.log t) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h4 : (|C| + 1) * (r * t - 1 - Real.log t) = ε / 2 * r - (|C| + 1) * (1 + Real.log t) := by
    rw [← ht1]; ring
  have h5 : ε / 2 * r ≤ ε / 2 * (B - 2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  nlinarith
end GlobalTheory.BdExtend
