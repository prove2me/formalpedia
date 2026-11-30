-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.bar_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:23.077992+00:00
-- url     : https://prove2.me/submissions/960f9126-9663-423c-a57b-be5486a8cac9

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Theorems.hex_00.hex_e2.Thm_GlobalTheory_ZarhinFam_form_transpose
import Theorems.hex_b5.hex_c5.Thm_GlobalTheory_ZarhinFam_form_mul_formInv
import Theorems.hex_d3.hex_5d.Thm_GlobalTheory_ZarhinFam_formInv_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinFam
theorem _root_.solution {d : ℕ} (hd : 0 < d) (a : ord d) : bar d (bar d a) = a := by
  ext1
  simp only [bar_coe, Matrix.transpose_mul, Matrix.transpose_transpose, form_transpose, formInv_transpose]
  calc form d * (formInv d * ((a : Matrix _ _ ℤ) * form d)) * formInv d
      = (form d * formInv d) * (a : Matrix _ _ ℤ) * (form d * formInv d) := by simp only [Matrix.mul_assoc]
    _ = (a : Matrix _ _ ℤ) := by rw [form_mul_formInv hd, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.ZarhinFam
