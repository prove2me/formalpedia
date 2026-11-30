-- Prove2me | solution 1 for GlobalTheory.MassConj.mem_stabilizer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:19.945404+00:00
-- url     : https://prove2.me/submissions/4b15071f-f53b-4bdf-acdc-7954171ece20

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Theorems.hex_28.hex_fc.Thm_GlobalTheory_MassConj_smul_elt
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_MassConj_smul_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MassConj.smul_elt
attribute [local simp] GlobalTheory.MassConj.smul_pt

set_option autoImplicit false
open GlobalTheory GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
namespace GlobalTheory.MassConj
theorem _root_.solution (δ : H) (p : ConjPair H X) :
    δ ∈ MulAction.stabilizer H p ↔ δ * p.elt = p.elt * δ ∧ δ • p.pt = p.pt := by
  rw [MulAction.mem_stabilizer_iff, ConjPair.ext_iff, smul_elt, smul_pt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    calc δ * p.elt = δ * p.elt * δ⁻¹ * δ := by group
      _ = p.elt * δ := by rw [h1]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]; group
end GlobalTheory.MassConj
