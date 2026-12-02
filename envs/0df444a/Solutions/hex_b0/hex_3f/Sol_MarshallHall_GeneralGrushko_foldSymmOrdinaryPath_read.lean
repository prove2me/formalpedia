-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmOrdinaryPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:38.549967+00:00
-- url     : https://prove2.me/submissions/6cfe1b66-bf77-4c99-a35b-1452e1ec7f07

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_21.hex_6d.Thm_MarshallHall_GeneralGrushko_foldSymmOrdinaryArrowPath_read
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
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
theorem _root_.solution {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (hp : foldSymmPathAvoid e₀ p) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀) _ _
      (foldSymmOrdinaryPath e₀ p hp)) =
      L.symmPathRead p := by
  induction p with
  | nil =>
      simp only [foldSymmOrdinaryPath.eq_def,
        BinaryLabelling.pathRead_nil, BinaryLabelling.symmPathRead_nil]
  | cons p e ih =>
      have hp' : foldSymmPathAvoid e₀ p ∧ symmAllArrow e ≠ e₀ ∧
          symmAllArrow e ≠ allArrowReverse e₀ := by
        simpa [foldSymmPathAvoid] using hp
      calc
        (@BinaryLabelling.pathRead G H (foldVertex a b)
          _ _ (foldQuiver e₀) (foldHasReverse e₀)
          (foldLabelling L e₀) _ _
          (foldSymmOrdinaryPath e₀ (p.cons e) hp)) =
            (@BinaryLabelling.pathRead G H (foldVertex a b)
              _ _ (foldQuiver e₀) (foldHasReverse e₀)
              (foldLabelling L e₀) _ _
              (foldSymmOrdinaryPath e₀ p hp'.1)) *
              (@BinaryLabelling.pathRead G H (foldVertex a b)
                _ _ (foldQuiver e₀) (foldHasReverse e₀)
                (foldLabelling L e₀) _ _
                (foldSymmOrdinaryArrowPath e₀ e hp'.2.1 hp'.2.2)) := by
          rw [foldSymmOrdinaryPath]
          exact @BinaryLabelling.pathRead_comp G H (foldVertex a b)
            _ _ (foldQuiver e₀) (foldHasReverse e₀) (foldLabelling L e₀)
            _ _ (foldSymmOrdinaryPath e₀ p hp'.1) _
              (foldSymmOrdinaryArrowPath e₀ e hp'.2.1 hp'.2.2)
        _ = L.symmPathRead p * L.symmPathRead e.toPath := by
          rw [ih hp'.1,
            foldSymmOrdinaryArrowPath_read L e₀ e hp'.2.1 hp'.2.2,
            L.symmPathRead_toPath]
        _ = L.symmPathRead (p.cons e) := by
          rw [← Path.comp_toPath_eq_cons, L.symmPathRead_comp,
            L.symmPathRead_toPath]
end MarshallHall.GeneralGrushko
