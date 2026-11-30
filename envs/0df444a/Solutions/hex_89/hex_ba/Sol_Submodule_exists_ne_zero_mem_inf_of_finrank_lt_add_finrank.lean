-- Prove2me | solution 1 for Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:35.836273+00:00
-- url     : https://prove2.me/submissions/ef96156b-a8d8-408c-b3aa-cfc4f1db6a54

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
namespace Submodule
theorem _root_.solution (U V : Submodule 𝕜 E)
    (h : finrank 𝕜 E < finrank 𝕜 U + finrank 𝕜 V) :
    ∃ x : E, x ∈ U ∧ x ∈ V ∧ x ≠ 0 := by
  have hne : U ⊓ V ≠ ⊥ := by
    intro hbot
    have hle : finrank 𝕜 U + finrank 𝕜 V ≤ finrank 𝕜 E := by
      calc
        finrank 𝕜 U + finrank 𝕜 V =
            finrank 𝕜 (U ⊔ V : Submodule 𝕜 E) + finrank 𝕜 (U ⊓ V : Submodule 𝕜 E) := by
          rw [Submodule.finrank_sup_add_finrank_inf_eq]
        _ = finrank 𝕜 (U ⊔ V : Submodule 𝕜 E) := by
          rw [hbot, finrank_bot, add_zero]
        _ ≤ finrank 𝕜 E :=
          Submodule.finrank_le _
    exact (not_lt_of_ge hle) h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff (U ⊓ V)).mp hne
  exact ⟨x, hx.1, hx.2, hx0⟩
end Submodule
