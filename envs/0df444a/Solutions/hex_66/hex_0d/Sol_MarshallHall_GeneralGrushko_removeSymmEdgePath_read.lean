-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeSymmEdgePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:37.905694+00:00
-- url     : https://prove2.me/submissions/4128265e-4a0e-4f7c-b6ec-d8a09ef6f91c

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_f2.hex_ad.Thm_MarshallHall_GeneralGrushko_removeEdgePath_read
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_41.hex_e5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_map_of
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


attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) x y) :
    (@BinaryLabelling.symmPathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn)
      (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removeSymmEdgePath e₀ ha hn e)) =
      (removePotential (v := v) L e₀ color (show V from x))⁻¹ *
        separatedMap (L.symmLabel e) *
        removePotential (v := v) L e₀ color (show V from y) := by
  cases e with
  | inl f =>
      simp only [removeSymmEdgePath]
      have hmap :=
        @BinaryLabelling.symmPathRead_map_of G H (RemovedVertex v) _ _
          (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
          (removeLabelling L e₀ ha hn color hmono)
          _ _
          (removeEdgePath e₀ ha hn f)
      exact hmap.trans (removeEdgePath_read L e₀ ha hn color hmono f)
  | inr f =>
      simp only [removeSymmEdgePath]
      have hmap :=
        @BinaryLabelling.symmPathRead_map_of G H (RemovedVertex v) _ _
          (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
          (removeLabelling L e₀ ha hn color hmono)
          _ _
          (removeEdgePath e₀ ha hn (Quiver.reverse f))
      have h := removeEdgePath_read L e₀ ha hn color hmono
        (Quiver.reverse f)
      have hread :
          (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removeLabelling L e₀ ha hn color hmono) _ _
            (removeEdgePath e₀ ha hn (Quiver.reverse f))) = _ := h
      exact hmap.trans (hread.trans (by
        simp only [BinaryLabelling.symmLabel]
        erw [L.reverse_label]
        ))
end MarshallHall.GeneralGrushko
