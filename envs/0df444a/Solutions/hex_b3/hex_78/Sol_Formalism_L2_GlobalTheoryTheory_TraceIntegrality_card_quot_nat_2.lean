-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.card_quot_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:22:09.699148+00:00
-- url     : https://prove2.me/submissions/3494cb66-2b60-49de-a6e1-0bdfae93271c

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem solution (E : Type) [Field E] [NumberField E] (T : ℕ) :
    Nat.card (𝓞 E ⧸ Ideal.span {((T : ℕ) : 𝓞 E)}) = T ^ Module.finrank ℚ E := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  have e : ((T : ℕ) : 𝓞 E) = algebraMap ℤ (𝓞 E) (T : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow]
  simp

