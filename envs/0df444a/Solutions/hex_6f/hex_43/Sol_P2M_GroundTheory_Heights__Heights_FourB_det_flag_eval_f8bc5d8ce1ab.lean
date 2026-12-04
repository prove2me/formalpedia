-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_det_flag_eval_f8bc5d8ce1ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:58:17.049573+00:00
-- url     : https://prove2.me/submissions/e23e0c43-ef6b-4bd0-9df9-41d62164a2b1

import Mathlib
import Definitions.hex_92.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsLine
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Theorems.hex_0b.hex_17.Thm_P2M_GroundTheory_Heights__Heights_FourB_lowerMatrix_strict_2110b5ac3e82
import Theorems.hex_e8.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_FourB_colPoly_eval_e4846f8558e5
import Theorems.hex_f0.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FourB_rowPoly_eval_c3b96230d097
import Theorems.hex_fc.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_FourB_det_gram_d092f848ed8c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open Polynomial Matrix
noncomputable section
variable {N : ℕ} (p i : ℕ) (hi : i ≤ N)
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (u : LowerPair N → ℂ) (t : ℝ) :
    ((((1 : Matrix (Fin N) (Fin N) ℂ) + lowerMatrix (t • u)).submatrix id
        (Fin.castLE hi)).conjTranspose * signatureForm N p *
        ((1 + lowerMatrix (t • u)).submatrix id (Fin.castLE hi))).det =
      (sigTop p i hi).det *
        ((1 + (X ^ 2 : ℂ[X]) • kerPoly p i hi (lowerMatrix u)).det).eval (t : ℂ) := by
  have hS : signatureForm N p = ((signatureForm N p).map C).map (evalRingHom (t : ℂ)) := by
    refine Matrix.ext fun a b => ?_
    simp
  rw [← rowPoly_eval, ← colPoly_eval, hS, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [show ∀ M : Matrix (Fin i) (Fin i) ℂ[X], (M.map (evalRingHom (t : ℂ))).det =
      evalRingHom (t : ℂ) M.det from fun M => ((evalRingHom (t : ℂ)).map_det M).symm]
  rw [det_gram p i hi (lowerMatrix_strict u)]
  simp
end GroundTheory.Heights₂.Heights.FourB
