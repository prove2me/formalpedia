-- Prove2me | solution 1 for BN.IsCompletelyPositive.exists_repr_of_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:06:41.055031+00:00
-- url     : https://prove2.me/submissions/60e0e13e-9057-413c-8a79-83826af9fd2a

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Theorems.hex_12.hex_c3.Thm_BN_IsCompletelyPositive_exists_repr_card_le

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) :
    ∃ p : Fin (Fintype.card n * Fintype.card n) → n → ℝ,
      (∀ a i, 0 ≤ p a i) ∧ C = ∑ a, vecMulVec (p a) (p a) := by
  obtain ⟨q, hq, p, hp, rfl⟩ := hC.exists_repr_card_le
  set N := Fintype.card n * Fintype.card n
  let pPad : Fin N → n → ℝ := fun a ↦ if h : a.1 < q then p ⟨a.1, h⟩ else 0
  refine ⟨pPad, ?_, ?_⟩
  · intro a i
    dsimp [pPad]
    split_ifs
    · exact hp _ _
    · exact le_rfl
  · symm
    let e : Fin q ≃ { a : Fin N // a.1 < q } :=
      { toFun := fun i ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hq⟩, i.2⟩
        invFun := fun a ↦ ⟨a.1.1, a.2⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun a ↦ by ext; rfl }
    calc
      ∑ a, vecMulVec (pPad a) (pPad a)
          = ∑ a ∈ Finset.univ.filter fun a : Fin N ↦ a.1 < q,
              vecMulVec (pPad a) (pPad a) := by
            rw [← Finset.sum_filter_of_ne (p := fun a : Fin N ↦ a.1 < q)]
            intro a _ hne
            by_contra h
            exact hne (by simp [pPad, h])
      _ = ∑ a : { a : Fin N // a.1 < q }, vecMulVec (pPad a.1) (pPad a.1) :=
            Finset.sum_subtype _ (fun _ ↦ by simp) _
      _ = ∑ i, vecMulVec (p i) (p i) := by
            refine Fintype.sum_equiv e.symm _ _ ?_
            intro a
            have ha : a.1.1 < q := a.2
            simp [pPad, e, ha]
end IsCompletelyPositive
end BN
