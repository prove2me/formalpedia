-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.apply_mul_centralSection_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:15:04.642512+00:00
-- url     : https://prove2.me/submissions/87fda6d8-4acc-4b48-b9a8-f9dcfc5e2adf

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (x : AdelicGLn.AdelicGL K n) (s : {r : ℝ // 0 < r}) :
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * Reduction.centralSection K n s) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) x := by
  rw [← Reduction.centralSection_mul_comm]
  exact hφ s x
end GroundTheory.Automorphic.AutomorphicForm
