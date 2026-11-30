-- Prove2me | solution 1 for BN.exists_eq_succAbove_of_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:28:49.212082+00:00
-- url     : https://prove2.me/submissions/277336df-ab40-4370-8a79-632011631807

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {f : Fin 2 → Fin 3} (hf : StrictMono f) :
    ∃ k : Fin 3, f = Fin.succAbove k := by
  have hinj := hf.injective
  have hcard : (Finset.univ.image f).card = 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hex : ∃ k, k ∉ Finset.univ.image f := by
    by_contra! h
    have : Finset.univ.image f = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨k, hk⟩ := hex
  have himg : Finset.univ.image f = ({k}ᶜ : Finset (Fin 3)) := by
    rw [Finset.compl_singleton]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact hk hx
    · simp [hcard, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  have hfmem : ∀ x, f x ∈ ({k}ᶜ : Finset (Fin 3)) := by
    intro x
    rw [← himg]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have huniq :=
    Finset.orderEmbOfFin_unique
      (by simp [Finset.card_compl] : ({k}ᶜ : Finset (Fin 3)).card = 2) hfmem hf
  refine ⟨k, huniq.trans ?_⟩
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb]
  rfl
end BN
