-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Act.CL.smz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:13:07.520542+00:00
-- url     : https://prove2.me/submissions/6501ce58-d0fd-41f2-9d20-21c077e9c8c2

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
theorem solution {i j k l : Fin n ⊕ Fin n} (h : j ≠ k) (c d : R) : Matrix.single i j c * Matrix.single k l d = 0 := by 
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.single_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : j = m
  · subst hm; simp [h.symm]
  · simp [hm]
