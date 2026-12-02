-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmPathAvoid_or_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:30.135151+00:00
-- url     : https://prove2.me/submissions/896a2039-1524-4792-8840-4bdc9ad23495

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
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    foldSymmPathAvoid e₀ p ∨ SymmEdgeOccurrence (qV := qV) e₀ p := by
  induction p with
  | nil =>
      exact Or.inl (by simp [foldSymmPathAvoid])
  | cons p e ih =>
      rcases ih with hp | hocc
      · by_cases he₀ : symmAllArrow e = e₀
        · exact Or.inr ⟨_, _, p, e, Path.nil, by
            rw [← Path.comp_toPath_eq_cons]
            simp, Or.inl he₀⟩
        · by_cases her : symmAllArrow e = allArrowReverse e₀
          · exact Or.inr ⟨_, _, p, e, Path.nil, by
              rw [← Path.comp_toPath_eq_cons]
              simp, Or.inr her⟩
          · exact Or.inl (by
              simpa [foldSymmPathAvoid] using ⟨hp, he₀, her⟩)
      · rcases hocc with ⟨u, z, r, f, s, hps, hf⟩
        exact Or.inr ⟨u, z, r, f, s.comp e.toPath, by
          rw [← Path.comp_toPath_eq_cons, hps]
          simp only [Path.comp_assoc], hf⟩
end MarshallHall.GeneralGrushko
