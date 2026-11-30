-- Prove2me | solution 1 for PI.PairCorankPos.W.eq_zero_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:14.274952+00:00
-- url     : https://prove2.me/submissions/083e6c65-709b-42e0-95ed-4b28c5b62a94

import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n E) (v : n → E)
    (hA : A.det ≠ 0) (h : A *ᵥ v = 0) : v = 0  := by
  exact Matrix.eq_zero_of_mulVec_eq_zero hA h

