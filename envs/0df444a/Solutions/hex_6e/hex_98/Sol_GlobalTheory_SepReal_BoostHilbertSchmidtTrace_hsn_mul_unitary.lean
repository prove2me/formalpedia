-- Prove2me | solution 1 for GlobalTheory.SepReal.BoostHilbertSchmidtTrace.hsn_mul_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:27.387815+00:00
-- url     : https://prove2.me/submissions/3d3f4c04-8fe5-4293-887a-ee9fbf8ea466

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPositiveBlockColumnEqStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoostDecompositionNormBoundOfEmbeddingLaws
import Theorems.hex_a5.hex_28.Thm_GlobalTheory_SepReal_BoostHilbertSchmidtTrace_hsn_sq_eq_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.BoostHilbertSchmidtTrace
namespace GlobalTheory.SepReal.BoostHilbertSchmidtTrace
theorem _root_.solution {m : ℕ} (M U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) : hsn (M * U) = hsn M := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h : ((hsn (M * U) ^ 2 : ℝ) : ℂ) = ((hsn M ^ 2 : ℝ) : ℂ) := by
    rw [hsn_sq_eq_trace, hsn_sq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul]
  have h2 : hsn (M * U) ^ 2 = hsn M ^ 2 := by exact_mod_cast h
  have h0 : 0 ≤ hsn (M * U) := Real.sqrt_nonneg _
  have h1 : 0 ≤ hsn M := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (hsn (M * U) - hsn M), sq_nonneg (hsn (M * U) + hsn M)]
end GlobalTheory.SepReal.BoostHilbertSchmidtTrace
