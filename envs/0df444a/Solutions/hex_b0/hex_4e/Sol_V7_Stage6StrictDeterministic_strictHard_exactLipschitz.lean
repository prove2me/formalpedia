-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHard_exactLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:06.605135+00:00
-- url     : https://prove2.me/submissions/9fee23bf-73f3-4672-a8d0-e140e34a85b2

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e9.hex_37.Thm_V7_Stage6StrictDeterministic_strictHardDerivative_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_fc.hex_fb.Thm_V7_Stage6StrictDeterministic_hardSlope_lipschitz
import Theorems.hex_75.hex_45.Thm_V7_Stage6StrictDeterministic_hardSlope_of_le
import Theorems.hex_c4.hex_b6.Thm_V7_Stage6StrictDeterministic_hardSlope_of_middle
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
    ExactGradientLipschitzConstant (hardOracle eps x0 H) ((2 * eps) / H) := by
  constructor
  · intro x y
    change |hardSlope eps H (x 0 - x0 0) - hardSlope eps H (y 0 - x0 0)| ≤
      (2 * eps / H) * |x 0 - y 0|
    have hs := hardSlope_lipschitz heps hH (x 0 - x0 0) (y 0 - x0 0)
    convert hs using 1 <;> ring
  · intro L' hL'
    let xH : StrictPoint := fun _ ↦ x0 0 + H
    let x2H : StrictPoint := fun _ ↦ x0 0 + 2 * H
    have hb := hL' xH x2H
    have hsH : hardSlope eps H H = -(2 * eps) := hardSlope_of_le le_rfl
    have hs2H : hardSlope eps H (2 * H) = 0 := by
      rw [hardSlope_of_middle (by linarith : H < 2 * H) (by linarith : 2 * H ≤ 3 * H)]
      field_simp [ne_of_gt hH]
      ring
    have hbound0 : 2 * eps ≤ L' * |H - 2 * H| := by
      simpa [hardOracle, xH, x2H, strictHardDerivative_apply, hsH, hs2H,
        abs_of_pos heps] using hb
    have habs : |H - 2 * H| = H := by
      rw [show H - 2 * H = -H by ring, abs_neg, abs_of_pos hH]
    rw [habs] at hbound0
    have hbound : 2 * eps ≤ L' * H := hbound0
    exact (div_le_iff₀ hH).mpr hbound
end V7.Stage6StrictDeterministic
