-- Prove2me | solution 1 for GlobalTheory.ModularLattice.one_mem_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:25.983442+00:00
-- url     : https://prove2.me/submissions/071aba72-7995-42de-b43f-7a4e65373e81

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
theorem _root_.solution {b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) : (1 : E) ∈ b * b⁻¹ := by
  rw [mul_inv_cancel₀ hb]; exact FractionalIdeal.one_mem_one _
end GlobalTheory.ModularLattice
