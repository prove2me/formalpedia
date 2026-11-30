-- Prove2me | solution 1 for NUS.exists_enum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:09.480417+00:00
-- url     : https://prove2.me/submissions/62a3d374-7ffc-4332-ac05-ba864e2d94d9

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {γ : Type*} (B : Finset γ) :
    ∃ a : Fin B.card ↪ γ, Finset.univ.map a = B := by
  classical
  let e : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  refine ⟨⟨fun i => (e.symm i : γ), fun i j hij => ?_⟩, ?_⟩
  · exact e.symm.injective (Subtype.coe_injective hij)
  · ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by change (e.symm (e ⟨x, hx⟩) : γ) = x; exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
end NUS
