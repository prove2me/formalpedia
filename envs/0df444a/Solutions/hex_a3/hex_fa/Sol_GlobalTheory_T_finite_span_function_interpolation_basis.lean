-- Prove2me | solution 1 for GlobalTheory.T.finite_span_function_interpolation_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:40:59.370056+00:00
-- url     : https://prove2.me/submissions/60750c21-c855-405c-881c-07353567318c

import Mathlib
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpanFunctionInterpolationBasis
import Mathlib
import Definitions.hex_9a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpanFunctionInterpolationBasisStatement
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_exists_interpolation_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Type) (r : ℕ) (g : Fin r → Y → ℂ), ∃ (r' : ℕ) (g' : Fin r' → Y → ℂ) (c : Fin r' → Y),
    (∀ j, g' j ∈ Submodule.span ℂ (Set.range g)) ∧
    ∀ φ ∈ Submodule.span ℂ (Set.range g), ∀ y, φ y = ∑ j, φ (c j) * g' j y := by
  first | exact @GlobalTheory.exists_interpolation_basis | exact GlobalTheory.exists_interpolation_basis | (intros; apply GlobalTheory.exists_interpolation_basis <;> assumption)
end _root_.GlobalTheory.T
