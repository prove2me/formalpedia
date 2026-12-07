-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecToC.entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:18.189699+00:00
-- url     : https://prove2.me/submissions/41a7d153-25ef-4a75-81de-3955e4be1619

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B
namespace GlobalTheory.CompanionTheory.SecToC
theorem _root_.solution (o : GL (Fin 3) ℂ) (ho : o ∈ Ad3.K.U3) (i j : Fin 3) :
    ‖(o : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by
  have h1 : (o.val * o.valᴴ) i i = 1 := by
    rw [show o.val * o.valᴴ = 1 from ho, Matrix.one_apply_eq]
  have h2 : ∑ k, ‖o.val i k‖ ^ 2 = 1 := by
    have : ((∑ k, ‖o.val i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    exact_mod_cast this
  have h3 : ‖o.val i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun k => ‖o.val i k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
  nlinarith [norm_nonneg (o.val i j)]
end GlobalTheory.CompanionTheory.SecToC
