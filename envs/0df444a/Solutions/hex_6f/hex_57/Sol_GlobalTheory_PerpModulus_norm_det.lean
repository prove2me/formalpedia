-- Prove2me | solution 1 for GlobalTheory.PerpModulus.norm_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:23:06.518878+00:00
-- url     : https://prove2.me/submissions/42a31ffa-1af5-4b61-8d46-15c26b4ebe1d

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution (m : Formalism.REAL.UJ ε) : ‖(uMat m).det‖ = 1 := by
  have hm : (uMat m)ᴴ * Formalism.REAL.Jm ε * uMat m = Formalism.REAL.Jm ε := m.2
  have hJ : (Formalism.REAL.Jm ε).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (Formalism.REAL.Jm_mul_self ε)).ne_zero
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hd
  have h1 : star (uMat m).det * (uMat m).det = 1 := by
    have h0 : (star (uMat m).det * (uMat m).det - 1) * (Formalism.REAL.Jm ε).det = 0 := by
      linear_combination hd
    rcases mul_eq_zero.mp h0 with h | h
    · linear_combination h
    · exact absurd h hJ
  have h2 : ‖(uMat m).det‖ * ‖(uMat m).det‖ = 1 := by
    calc ‖(uMat m).det‖ * ‖(uMat m).det‖ = ‖star (uMat m).det * (uMat m).det‖ := by
          rw [norm_mul, norm_star]
      _ = 1 := by rw [h1, norm_one]
  rcases mul_self_eq_one_iff.mp h2 with h | h
  · exact h
  · linarith [norm_nonneg (uMat m).det]
end GlobalTheory.PerpModulus
