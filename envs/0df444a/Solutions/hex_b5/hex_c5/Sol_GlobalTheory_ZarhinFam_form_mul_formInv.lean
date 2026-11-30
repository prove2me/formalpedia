-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.form_mul_formInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:27.176241+00:00
-- url     : https://prove2.me/submissions/b745a79c-deb0-4e81-a4cf-31c3c35132e7

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Theorems.hex_56.hex_74.Thm_GlobalTheory_ZarhinFam_quat_transpose_mul
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_ZarhinFam_quat_mul_transpose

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
theorem _root_.solution {d : ℕ} (hd : 0 < d) : form d * formInv d = 1 := by
  have h1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  rw [form, formInv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.mul_neg, quat_transpose_mul, h1]; simp [sub_smul]
  · simp
  · simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, smul_neg, add_neg_cancel]
  · rw [Matrix.mul_neg, quat_mul_transpose, h1]; simp [sub_smul]
end GlobalTheory.ZarhinFam
