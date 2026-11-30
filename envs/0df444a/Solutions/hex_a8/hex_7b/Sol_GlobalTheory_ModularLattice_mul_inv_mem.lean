-- Prove2me | solution 1 for GlobalTheory.ModularLattice.mul_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:57.907061+00:00
-- url     : https://prove2.me/submissions/250e3170-3118-4169-a185-e6a28fb7c938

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
theorem _root_.solution {A b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) {z u : E} (hz : z ∈ A * b) (hu : u ∈ b⁻¹) :
    u * z ∈ A := by
  have := FractionalIdeal.mul_mem_mul hz hu
  rwa [mul_assoc, mul_inv_cancel₀ hb, mul_one, mul_comm] at this
end GlobalTheory.ModularLattice
