-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHard_coercive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:13.331918+00:00
-- url     : https://prove2.me/submissions/1b239f1e-0800-4443-9bf0-e706ba4754a3

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_16.Thm_V7_Stage6StrictDeterministic_strictHardFamily_eq_hardValue
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_5e.hex_d4.Thm_V7_Stage6StrictDeterministic_hardValue_linear_lower
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil


attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (x0 : StrictPoint)
    (heps : 0 < eps) (hH : 0 < H) :
    IsCoerciveReal (strictHardFamily eps x0 H) := by
  intro B
  let g : ℝ := 2 * eps
  let R : ℝ := |x0 0| + 4 * H + |B| / g + 1
  have hg : 0 < g := by dsimp [g]; linarith
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  refine ⟨R, hR, ?_⟩
  intro x hx
  have htriangle : |x 0| - |x0 0| ≤ |x 0 - x0 0| := by
    exact abs_sub_abs_le_abs_sub _ _
  have hlarge : 4 * H + |B| / g + 1 ≤ |x 0 - x0 0| := by
    dsimp [R] at hx
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlarge hg.le
  have hcancel : g * (|B| / g) = |B| := by field_simp [ne_of_gt hg]
  have hB : B ≤ g * |x 0 - x0 0| - 4 * g * H := by
    have hBabs : B ≤ |B| := le_abs_self B
    nlinarith
  rw [strictHardFamily_eq_hardValue]
  exact hB.trans (by simpa [g] using hardValue_linear_lower heps hH (x 0 - x0 0))
end V7.Stage6StrictDeterministic
