-- Prove2me | solution 1 for BookProof.QuantizationWeyl.weyl_shift
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T10:42:33.827984+00:00
-- url     : https://prove2.me/submissions/f7672d81-0940-4391-9238-4579f380d250

-- Generated from ChapterQuantizationWeyl.lean — solution of BookProof.QuantizationWeyl.weyl_shift
import Mathlib
import Definitions.hex_0d.hex_d1.Def_ChapterQuantizationWeyl
import Theorems.hex_24.hex_a0.Thm_BookProof_QuantizationWeyl_Heis_mul
import Theorems.hex_84.hex_9e.Thm_BookProof_QuantizationWeyl_exp_Ngen
import Theorems.hex_ca.hex_07.Thm_BookProof_QuantizationWeyl_smul_Xgen
import Theorems.hex_d6.hex_ba.Thm_BookProof_QuantizationWeyl_smul_Ygen
import Theorems.hex_6c.hex_dd.Thm_BookProof_QuantizationWeyl_sum_YZ
import Theorems.hex_97.hex_c3.Thm_BookProof_QuantizationWeyl_smul_neg_Xgen
open BookProof.QuantizationWeyl



open NormedSpace
open scoped Matrix


attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option maxHeartbeats 1000000 in
theorem solution (a b : ℝ) :
    NormedSpace.exp (a • Xgen) * NormedSpace.exp (b • Ygen) * NormedSpace.exp (-(a • Xgen))
      = NormedSpace.exp (b • Ygen + (a * b) • Zgen) := by

  rw [sum_YZ, smul_neg_Xgen, smul_Xgen, smul_Ygen,
    exp_Ngen, exp_Ngen, exp_Ngen, exp_Ngen, Heis_mul, Heis_mul]
  norm_num
