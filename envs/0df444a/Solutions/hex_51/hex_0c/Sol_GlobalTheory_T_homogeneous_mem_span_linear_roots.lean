-- Prove2me | solution 1 for GlobalTheory.T.homogeneous_mem_span_linear_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:35:53.138834+00:00
-- url     : https://prove2.me/submissions/74dccb42-e7fd-455e-b820-d40b3d224c46

import Mathlib
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRoots
import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_3d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRootsStatement
import Theorems.hex_3d.hex_54.Thm_GlobalTheory_PowLinSpan_span_pow_linRoot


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N d : ℕ) (Q : MvPolynomial (ι × Fin N) ℝ), Q.IsHomogeneous d →
    Q ∈ Submodule.span ℝ ((fun u => Formalism.DegreeFormula.linRoot u ^ d) '' {u : ι → Fin N → ℝ | ∀ τ, StrictAnti (u τ)}) := by
  first | exact @GlobalTheory.PowLinSpan.span_pow_linRoot | exact GlobalTheory.PowLinSpan.span_pow_linRoot | (intros; apply GlobalTheory.PowLinSpan.span_pow_linRoot <;> assumption)
end _root_.GlobalTheory.T
