-- Prove2me | solution 1 for GlobalTheory.ModularLattice.conj_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:09:30.187799+00:00
-- url     : https://prove2.me/submissions/fb69b2d0-9807-454a-8765-f4b8b776a179

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_ModularLattice_map_algebraMap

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
theorem _root_.solution {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) {A : FractionalIdeal (𝓞 E)⁰ E} (hA0 : A ≠ 0)
    (hA : ∀ z ∈ A, σ z ∈ A) : ∀ z ∈ A⁻¹, σ z ∈ A⁻¹ := by
  intro z hz
  rw [FractionalIdeal.mem_inv_iff hA0] at hz ⊢
  intro y hy
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 (hz (σ y) (hA y hy))
  refine (FractionalIdeal.mem_one_iff _).2 ⟨conjO σ o, ?_⟩
  rw [← map_algebraMap, ho, map_mul, hσ]
end GlobalTheory.ModularLattice
