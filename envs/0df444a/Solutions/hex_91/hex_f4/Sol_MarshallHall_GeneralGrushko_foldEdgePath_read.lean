-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldEdgePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:39.852226+00:00
-- url     : https://prove2.me/submissions/f373445e-eae5-47a5-9186-182bb426fcf2

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_99.hex_82.Thm_MarshallHall_GeneralGrushko_foldOrdinaryPath_read
import Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast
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
theorem _root_.solution {a b : V} (L : BinaryLabelling (G := G)
    (H := H) (V := V)) (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a) {x y : V} (e : x ⟶ y)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : L.pathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀)
      _ _
      (foldEdgePath e₀ ha e q hq)) = L.pathRead e.toPath := by
  classical
  by_cases h : allArrowOf e = e₀
  · simp only [foldEdgePath, dif_pos h, BinaryLabelling.pathRead_cast]
    rw [foldOrdinaryPath_read L e₀ q.reverse (foldPathAvoid_reverse e₀ q hq)]
    rw [BinaryLabelling.pathRead_reverse L q, hread, inv_inv]
    rw [L.pathRead_toPath]
    have hlabel : L.label e = allArrowLabel L e₀ := by
      calc
        L.label e = allArrowLabel L (allArrowOf e) := by rfl
        _ = allArrowLabel L e₀ := congrArg (allArrowLabel L) h
    exact congrArg separatedMap hlabel.symm
  · by_cases h' : allArrowOf e = allArrowReverse e₀
    · simp only [foldEdgePath, dif_neg h, dif_pos h',
        BinaryLabelling.pathRead_cast]
      rw [foldOrdinaryPath_read L e₀ q hq, hread]
      rw [L.pathRead_toPath]
      have hlabel : L.label e = factorWordInv (allArrowLabel L e₀) := by
        calc
          L.label e = allArrowLabel L (allArrowOf e) := by rfl
          _ = allArrowLabel L (allArrowReverse e₀) := congrArg (allArrowLabel L) h'
          _ = factorWordInv (allArrowLabel L e₀) := by
            change L.label (Quiver.reverse (allArrowHom e₀)) =
              factorWordInv (L.label (allArrowHom e₀))
            exact L.reverse_label (allArrowHom e₀)
      rw [hlabel, separatedMap_factorWordInv]
    · simp only [foldEdgePath, dif_neg h, dif_neg h']
      rfl
end MarshallHall.GeneralGrushko
