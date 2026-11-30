-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_scaled_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:34:56.566204+00:00
-- url     : https://prove2.me/submissions/ebba75ea-e2bb-4424-9f9f-f775cfdb8300

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_2f.hex_f1.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_concrete_spec
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    lpNorm p ((1 / chi) •
      selectedDisplacement (repairKernelBase p d) chi ell x) ≤ 1 := by
  have hs := (selectedDisplacement_concrete_spec hp hd hchi ell hlip x).2
  change O3.lpNorm p ((1 / chi) •
    selectedDisplacement (repairKernelBase p d) chi ell x) ≤ 1
  rw [O3.Stage2RouteC.lpNorm_smul (by linarith : 1 ≤ p),
    abs_of_pos (one_div_pos.mpr hchi)]
  rw [div_mul_eq_mul_div, div_le_one hchi]
  linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
