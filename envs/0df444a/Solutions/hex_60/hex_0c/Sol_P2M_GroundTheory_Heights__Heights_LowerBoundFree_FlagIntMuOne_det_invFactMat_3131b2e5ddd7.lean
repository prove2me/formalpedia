-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:31:44.490844+00:00
-- url     : https://prove2.me/submissions/0fb6060c-2aad-4301-861a-f57af51b8fc6

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Theorems.hex_05.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) :
    (invFactMat j m).det = ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) := by
  have hB : (Matrix.of fun r k : Fin m => ((j + r : ℕ).factorial : ℚ) * invFactMat j m r k) =
      Matrix.of fun r k : Fin m => (descPochhammer ℚ k).eval (((j + r : ℕ) : ℚ)) := by
    ext r k
    simp only [invFactMat, Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
    split_ifs with h
    · rw [← Nat.factorial_mul_descFactorial h]
      push_cast
      have : ((j + r - k : ℕ).factorial : ℚ) ≠ 0 := by positivity
      field_simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  have hV := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun r : Fin m => ((j + r : ℕ) : ℚ)) (fun k => descPochhammer ℚ (k : ℕ))
    (fun k => descPochhammer_natDegree ℚ k) (fun k => monic_descPochhammer ℚ k)
  rw [← hB, det_mul_column, det_vandermonde_shift] at hV
  have hP : (∏ i : Fin m, ((j + i : ℕ).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => by positivity
  rw [prod_div_distrib, eq_div_iff hP, hV, mul_comm]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
