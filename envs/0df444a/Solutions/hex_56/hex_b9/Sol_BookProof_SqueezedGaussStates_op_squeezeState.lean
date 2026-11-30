-- Prove2me | solution 1 for BookProof.SqueezedGaussStates.op_squeezeState
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:57:51.593973+00:00
-- url     : https://prove2.me/submissions/bd975d8a-89fa-4bd1-9d9e-72a219a92025

-- Generated from ChapterSqueezedGaussStates.lean — solution of BookProof.SqueezedGaussStates.op_squeezeState
import Mathlib
import Definitions.hex_08.hex_84.Def_ChapterSqueezedGaussStates
import Theorems.hex_44.hex_aa.Thm_BookProof_SqueezedGaussStates_sqCoef_top_succ
import Theorems.hex_ff.hex_5d.Thm_BookProof_SqueezedGaussStates_coordCombo_smul_add
import Theorems.hex_27.hex_cd.Thm_BookProof_SqueezedGaussStates_X_mul_coordCombo_even
import Theorems.hex_95.hex_f6.Thm_BookProof_SqueezedGaussStates_pderiv_coordCombo_even
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
open BookProof.SqueezedGaussStates




open MvPolynomial BookProof.HermiteProductCore BookProof.GaussCoordCombo

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (i : Fin d) (α γ v : ℝ) (M : ℕ) :
    ((α : ℝ) : ℂ) • (X i * squeezeState i v M)
        + ((γ : ℝ) : ℂ) • pderiv i (squeezeState i v M)
      = coordCombo i (opCoef α γ v M) 1 M := by

  rw [squeezeState, X_mul_coordCombo_even i _ M (sqCoef_top_succ v M),
    pderiv_coordCombo_even i _ M (sqCoef_top_succ v M), coordCombo_smul_add]
  rfl
