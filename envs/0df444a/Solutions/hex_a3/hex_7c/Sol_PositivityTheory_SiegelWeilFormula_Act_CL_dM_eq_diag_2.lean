-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Act.CL.dM_eq_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:16:23.663547+00:00
-- url     : https://prove2.me/submissions/4c8289a3-321f-4978-89f4-02ab8fc28f81

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)
theorem solution (x y : R) : dM i₀ x y = Matrix.diagonal (dg i₀ x y) := by 
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [dM, dg, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, ite_false]
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> by_cases hij : i = j <;> simp_all [eq_comm] <;> ring
  · simp
  · simp
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> by_cases hij : i = j <;> simp_all [eq_comm] <;> ring
