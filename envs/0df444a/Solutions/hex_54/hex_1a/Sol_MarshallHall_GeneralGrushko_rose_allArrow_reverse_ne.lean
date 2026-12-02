-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rose_allArrow_reverse_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:20.09216+00:00
-- url     : https://prove2.me/submissions/f262d1e9-acc9-4d51-9d57-59f5596f9adf

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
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
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (w : Fin n → List (Sum G H))
    (e : AllArrow (V := RoseVertex w)) :
    allArrowReverse e ≠ e := by
  rintro h
  cases e with
  | mk a be =>
    cases be with
    | mk b e =>
      cases e with
      | mk edge hsrc =>
        have hab : b = a := congrArg allArrowSource h
        subst b
        have hsnd : (⟨a, Quiver.reverse ⟨edge, hsrc⟩⟩ :
            Σ b : RoseVertex w, (a ⟶ b)) =
            ⟨a, ⟨edge, hsrc⟩⟩ := by
          injection h
        have hhom : (Quiver.reverse ⟨edge, hsrc⟩ : a ⟶ a) =
            ⟨edge, hsrc⟩ := by
          injection hsnd
        have hedge : RoseEdge.flip edge = edge := by
          have hedge' := congrArg Subtype.val hhom
          change RoseEdge.flip edge = edge at hedge'
          exact hedge'
        cases edge with
        | mk i k forward =>
          cases forward <;> simp [RoseEdge.flip] at hedge
end MarshallHall.GeneralGrushko
