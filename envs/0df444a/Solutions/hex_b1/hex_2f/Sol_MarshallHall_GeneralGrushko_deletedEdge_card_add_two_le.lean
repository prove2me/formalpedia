-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.deletedEdge_card_add_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:58.49007+00:00
-- url     : https://prove2.me/submissions/e82d5173-0096-4227-a3db-f87d223ad985

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (E : Type v) [Fintype E]
    (e₀ e₀' : E) (hne : e₀ ≠ e₀') :
    Fintype.card (deletedEdge E e₀ e₀') + 2 ≤ Fintype.card E := by
  classical
  let f : deletedEdge E e₀ e₀' ⊕ Fin 2 → E := fun x =>
    match x with
    | Sum.inl e => e.1
    | Sum.inr i => if i = 0 then e₀ else e₀'
  have hinj : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
        cases y with
        | inl y =>
            change x.1 = y.1 at h
            exact congrArg Sum.inl (Subtype.ext h)
        | inr j =>
            fin_cases j
            · exact False.elim (x.2.1 h)
            · exact False.elim (x.2.2 h)
    | inr i =>
        cases y with
        | inl y =>
            fin_cases i
            · exact False.elim (y.2.1 h.symm)
            · exact False.elim (y.2.2 h.symm)
        | inr j =>
            fin_cases i <;> fin_cases j
            · rfl
            · exfalso
              change e₀ = e₀' at h
              apply hne
              exact h
            · exfalso
              change e₀' = e₀ at h
              apply hne
              exact h.symm
            · rfl
  have hc := Fintype.card_le_of_injective f hinj
  simpa [f] using hc
end MarshallHall.GeneralGrushko
