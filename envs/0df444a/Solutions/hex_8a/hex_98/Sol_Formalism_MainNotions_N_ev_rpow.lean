-- Prove2me | solution 1 for Formalism.MainNotions.N.ev_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:37.481532+00:00
-- url     : https://prove2.me/submissions/77acd9aa-37e7-4b80-bddc-36e5ff2a3ead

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
theorem _root_.solution (K A κ α β : ℝ) (hκ : 0 < κ) (hα : 0 < α) (hβ : β < α) :
    ∀ᶠ x : ℝ in atTop, K * x ^ A * Real.exp (-(κ * x ^ α)) ≤ Real.exp (-(x ^ β)) := by
  have hab : 0 < α - β := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, x ^ (-(α - β)) < κ / 2 :=
    (tendsto_rpow_neg_atTop hab).eventually (eventually_lt_nhds (by linarith))
  have h2 : Tendsto (fun x : ℝ => (x ^ α) ^ (A / α) * Real.exp (-(κ / 2) * x ^ α)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / α) (κ / 2) (by linarith)).comp
      (tendsto_rpow_atTop hα)
  have h3 : ∀ᶠ x : ℝ in atTop, (x ^ α) ^ (A / α) * Real.exp (-(κ / 2) * x ^ α) < 1 / (|K| + 1) :=
    h2.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [h1, h3, eventually_gt_atTop 0] with x hx1 hx3 hx0
  have hxA : (x ^ α) ^ (A / α) = x ^ A := by
    rw [← Real.rpow_mul hx0.le, mul_div_cancel₀ A hα.ne']
  rw [hxA] at hx3
  have hxb : x ^ β ≤ κ / 2 * x ^ α := by
    have : x ^ β = x ^ (-(α - β)) * x ^ α := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hx1.le (Real.rpow_nonneg hx0.le α)
  have hE0 : 0 < Real.exp (-(κ / 2) * x ^ α) := Real.exp_pos _
  have hsplit : Real.exp (-(κ * x ^ α)) = Real.exp (-(κ / 2) * x ^ α) * Real.exp (-(κ / 2) * x ^ α) := by
    rw [← Real.exp_add]; congr 1; ring
  have hxA0 : 0 ≤ x ^ A := Real.rpow_nonneg hx0.le A
  have hK1 : K ≤ |K| + 1 := by have := le_abs_self K; linarith
  have hpos : 0 < |K| + 1 := by positivity
  have hK : K * x ^ A * Real.exp (-(κ / 2) * x ^ α) ≤ 1 := by
    calc K * x ^ A * Real.exp (-(κ / 2) * x ^ α)
        ≤ (|K| + 1) * (x ^ A * Real.exp (-(κ / 2) * x ^ α)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hK1 (mul_nonneg hxA0 hE0.le)
      _ ≤ (|K| + 1) * (1 / (|K| + 1)) := mul_le_mul_of_nonneg_left hx3.le hpos.le
      _ = 1 := by field_simp
  calc K * x ^ A * Real.exp (-(κ * x ^ α))
      = (K * x ^ A * Real.exp (-(κ / 2) * x ^ α)) * Real.exp (-(κ / 2) * x ^ α) := by
        rw [hsplit]; ring
    _ ≤ 1 * Real.exp (-(κ / 2) * x ^ α) := mul_le_mul_of_nonneg_right hK hE0.le
    _ = Real.exp (-(κ / 2) * x ^ α) := one_mul _
    _ ≤ Real.exp (-(x ^ β)) := Real.exp_le_exp.mpr (by linarith)
end Formalism.MainNotions.N
