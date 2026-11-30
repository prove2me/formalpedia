-- Prove2me | solution 1 for UpperTheory.Gal.Schur.tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:30.704289+00:00
-- url     : https://prove2.me/submissions/5021fa25-5060-4be6-83ea-f0e345be19a7

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_Vdm
import Theorems.hex_5d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Schur_det_pow_add_staircase_eq_0e7b2e6105c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur
namespace UpperTheory.Gal.Schur
theorem _root_.solution :
    Comparison₂ := by
  intro R _ _ n lam g
  have h := congrArg (aeval g) (GroundTheory.Heights₂.Heights.RestTerms.Schur.det_pow_add_staircase_eq lam)
  rw [AlgHom.map_det, map_mul] at h
  have hM : ((Matrix.of fun i j => (X j : MvPolynomial (Fin n) ℚ) ^ (lam i + (n - 1 - (i : ℕ)))).map
      (aeval g)) = Matrix.of fun i j => g j ^ (lam i + (n - 1 - (i : ℕ))) := by
    ext i j
    simp
  simp [AlgHom.mapMatrix_apply, GroundTheory.Heights₂.Heights.RestTerms.vandermondeOf, map_prod, hM] at h
  simpa [sch, vdm, altn, shift] using h.symm
end UpperTheory.Gal.Schur
