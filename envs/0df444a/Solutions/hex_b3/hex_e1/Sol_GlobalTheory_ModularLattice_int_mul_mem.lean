-- Prove2me | solution 1 for GlobalTheory.ModularLattice.int_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:04:08.653712+00:00
-- url     : https://prove2.me/submissions/e0f0e982-20b6-43c1-956e-b619e2df9683

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ModularLattice
theorem _root_.solution (A : FractionalIdeal (𝓞 E)⁰ E) (o : 𝓞 E) {z : E} (hz : z ∈ A) : algebraMap (𝓞 E) E o * z ∈ A := by
  rw [← Algebra.smul_def]; exact A.coeToSubmodule.smul_mem o hz
end GlobalTheory.ModularLattice
