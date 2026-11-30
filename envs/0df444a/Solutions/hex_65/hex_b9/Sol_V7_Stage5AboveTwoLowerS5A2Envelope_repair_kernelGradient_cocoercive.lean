-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repair_kernelGradient_cocoercive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:57:40.373734+00:00
-- url     : https://prove2.me/submissions/36a976ff-5f8b-4674-ab3a-80deca9c38b9

import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Theorems.hex_7c.hex_a4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_kernelHessian_unit_bound
import Theorems.hex_09.hex_35.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelGradient_cocoercive_on_unit_of_hessian_bound
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    KernelCocoerciveOnUnit p
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d)
      (kernelGradientVector (d := d) (kernelR0 p d) (repairTheta p d)) := by
  have hM : 0 ≤
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d) := by
    split_ifs
    · positivity
    · have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast
        (lt_of_lt_of_le (by decide : 1 < 2) hd))
      positivity
  exact kernelGradient_cocoercive_on_unit_of_hessian_bound
    (by linarith) (two_lt_kernelR0 hp hd) (one_lt_repairTheta hp hd)
    (two_mul_repairTheta_lt_kernelR0 hp hd) hM
    (repair_kernelHessian_unit_bound hp hd)
end V7.Stage5AboveTwoLowerS5A2Envelope
