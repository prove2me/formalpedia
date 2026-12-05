-- Prove2me | solution 1 for GlobalTheory.UnitaryCharRot.Jm_emb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:41:52.24898+00:00
-- url     : https://prove2.me/submissions/83d60737-e0ec-4f46-88bf-f5d0824116cd

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_UnitaryCharRot_Jm_diag
import Theorems.hex_f1.hex_80.Thm_GlobalTheory_UnitaryCharRot_sig_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCharRot
open Complex
variable {R S : ℕ}
variable (i0 : Fin R) (j0 : Fin S)
theorem solution : Jm R S * emb i0 j0 = emb i0 j0 * signatureOneOneForm := by
  rw [Jm_diag, sig_diag]
  ext k p; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; rcases k with k | k <;> fin_cases p <;> simp [emb, pl] <;>
    split_ifs <;> simp
