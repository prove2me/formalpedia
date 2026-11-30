-- Prove2me | solution 1 for AssocRealizations.SantosClass.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:09:42.586644+00:00
-- url     : https://prove2.me/submissions/b79312cc-5ba5-479e-ab85-d2eb65ab4148

-- Draft for Prove2Me's Lean 4.33.1 environment, mathlib 0df444a.
-- Target statement by @mikedeng1, Apache-2.0, from Formalpedia:
-- https://prove2.me/theorems/81c34601-b19a-4c9b-a5ca-78b25d7b8b26
-- The stronger theorem's accepted proof is by @Nickrobbins95:
-- https://prove2.me/submissions/516b0183-fdb1-40b8-8982-e919655de326
import Definitions.hex_15.hex_55.Def_AssocRealizations_SantosClass_Setting
import Theorems.hex_e8.hex_2b.Thm_AssocRealizations_TypesMeet_lemma_2_2

open ChvatalArtGallery.FanPartition
open AssocRealizations.SantosClass

theorem solution (n : ℕ)
    (π : Sym2 (Fin (n + 3)) ≃ Sym2 (Fin (n + 3)))
    (hdiag : ∀ e, IsDiagonal e ↔ IsDiagonal (π e))
    (hcross : ∀ e f, IsDiagonal e → IsDiagonal f →
      (Crosses e f ↔ Crosses (π e) (π f))) :
    ∃ r : Fin (n + 3), ∃ refl : Bool,
      ∀ e, IsDiagonal e → π e = Sym2.map (AssocRealizations.TypesMeet.dihedral r refl) e := by
  obtain ⟨r, refl, agreement, _⟩ :=
    AssocRealizations.TypesMeet.lemma_2_2 n π hdiag hcross
  exact ⟨r, refl, agreement⟩
