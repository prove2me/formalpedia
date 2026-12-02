-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmMapPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:01.313618+00:00
-- url     : https://prove2.me/submissions/97db0c33-9074-4b13-bc34-75bcfde2c5bd

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_c1.hex_21.Thm_MarshallHall_GeneralGrushko_foldSymmEdgePath_read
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
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    ∀ {x y : Symmetrify V}
      (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y),
      (@BinaryLabelling.pathRead G H (foldVertex a b)
        _ _ (foldQuiver e₀) (foldHasReverse e₀)
        (foldLabelling L e₀) _ _
        (foldSymmMapPath e₀ ha q hq p)) = L.symmPathRead p := by
  intro x y p
  induction p with
  | nil =>
      simp only [foldSymmMapPath, BinaryLabelling.pathRead_nil,
        BinaryLabelling.symmPathRead_nil]
  | cons p e ih =>
      calc
        (@BinaryLabelling.pathRead G H (foldVertex a b)
          _ _ (foldQuiver e₀) (foldHasReverse e₀)
          (foldLabelling L e₀) _ _
          (foldSymmMapPath e₀ ha q hq (p.cons e))) =
            (@BinaryLabelling.pathRead G H (foldVertex a b)
              _ _ (foldQuiver e₀) (foldHasReverse e₀)
              (foldLabelling L e₀) _ _
              (foldSymmMapPath e₀ ha q hq p)) *
              (@BinaryLabelling.pathRead G H (foldVertex a b)
                _ _ (foldQuiver e₀) (foldHasReverse e₀)
                (foldLabelling L e₀) _ _
                (foldSymmEdgePath e₀ ha e q hq)) := by
          rw [foldSymmMapPath]
          exact @BinaryLabelling.pathRead_comp G H (foldVertex a b)
            _ _ (foldQuiver e₀) (foldHasReverse e₀) (foldLabelling L e₀)
            _ _ (foldSymmMapPath e₀ ha q hq p) _
              (foldSymmEdgePath e₀ ha e q hq)
        _ = L.symmPathRead p * L.symmPathRead e.toPath := by
          rw [ih, foldSymmEdgePath_read L e₀ ha e q hq hread,
            L.symmPathRead_toPath]
        _ = L.symmPathRead (p.cons e) := by
          rw [← Path.comp_toPath_eq_cons, L.symmPathRead_comp,
            L.symmPathRead_toPath]
end MarshallHall.GeneralGrushko
