-- Prove2me | solution 1 for GlobalTheory.SmoothCentral.norm_det_of_inUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:26.803024+00:00
-- url     : https://prove2.me/submissions/3953d5d4-e74c-43cc-8a1b-89c0f35960f2

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.SmoothCentral
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) : ‖g.det‖ = 1 := by
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h
  have hJ : (Jm ε).det * (Jm ε).det = 1 := by rw [← Matrix.det_mul, Jm_mul_self, Matrix.det_one]
  have hJ0 : (Jm ε).det ≠ 0 := left_ne_zero_of_mul_eq_one hJ
  have h2 : star g.det * g.det = 1 := by
    have : (star g.det * g.det) * (Jm ε).det = 1 * (Jm ε).det := by linear_combination h
    exact mul_right_cancel₀ hJ0 this
  have h3 : ((Complex.normSq g.det : ℝ) : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self]; exact h2
  have h4 : Complex.normSq g.det = 1 := by exact_mod_cast h3
  have h5 : ‖g.det‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h4
  have := norm_nonneg g.det
  nlinarith
end GlobalTheory.SmoothCentral
