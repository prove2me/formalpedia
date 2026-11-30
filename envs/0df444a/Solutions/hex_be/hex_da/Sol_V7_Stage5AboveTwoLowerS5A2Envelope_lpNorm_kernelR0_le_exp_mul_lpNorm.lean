-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_kernelR0_le_exp_mul_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:49:19.599905+00:00
-- url     : https://prove2.me/submissions/4b8e8d15-e119-4a39-9577-80a79d5687a5

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Theorems.hex_52.hex_6c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpAmbientConstant_eq_rpow
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant
import Theorems.hex_47.hex_b2.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_le_lpNorm
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) (hregime : ¬ p ≤ 3 * Real.log d)
    (x : Point d) :
    lpNorm (kernelR0 p d) x ≤ Real.exp (1 / 3) * lpNorm p x := by
  have hr : kernelR0 p d = 3 * Real.log d := by
    rw [kernelR0, min_eq_right (le_of_not_ge hregime)]
  have hrpos : 0 < kernelR0 p d :=
    (two_lt_kernelR0 hp hd).trans' (by norm_num)
  have hrtwo : 2 < kernelR0 p d := two_lt_kernelR0 hp hd
  calc
    lpNorm (kernelR0 p d) x ≤
        lpAmbientConstant (kernelR0 p d) d * ‖x‖ :=
      lpNorm_le_ambientConstant (by linarith [hrtwo]) x
    _ ≤ lpAmbientConstant (kernelR0 p d) d * lpNorm p x := by
      gcongr
      · exact lpAmbientConstant_nonneg _ _
      · exact norm_le_lpNorm (by linarith) x
    _ = Real.exp (1 / 3) * lpNorm p x := by
      congr 1
      rw [lpAmbientConstant_eq_rpow hrpos, hr]
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
      rw [← Real.exp_log hdpos, ← Real.exp_mul]
      congr 1
      rw [Real.log_exp]
      field_simp [Real.log_ne_zero_of_pos_of_ne_one hdpos
        (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) hd)))]
end V7.Stage5AboveTwoLowerS5A2Envelope
