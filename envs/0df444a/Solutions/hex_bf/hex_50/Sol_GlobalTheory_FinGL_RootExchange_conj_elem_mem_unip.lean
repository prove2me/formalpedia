-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.conj_elem_mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:31.474475+00:00
-- url     : https://prove2.me/submissions/85c94567-23ce-460a-a60e-243252ffd00c

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_FinGL_RootExchange_mem_unip_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution {p q : Fin r} (h : p ≠ q) (hpq : p.val < q.val) (t : F) {g : GL (Fin r) F}
    (hg : g ∈ unip F r) : g⁻¹ * elem h t * g ∈ unip F r := by
  refine (unip F r).mul_mem ((unip F r).mul_mem ((unip F r).inv_mem hg) ?_) hg
  have e : ((elem h t : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) = 1 + Matrix.single p q t := rfl
  rw [mem_unip_iff, e]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.one_apply_eq, add_zero]
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.one_apply_ne, add_zero]
    · rintro rfl
      omega
    · rintro ⟨rfl, rfl⟩
      omega
end GlobalTheory.FinGL.RootExchange
