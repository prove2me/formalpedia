-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:35.227805+00:00
-- url     : https://prove2.me/submissions/3b244da3-bc3d-43bf-91af-32dbe73595aa

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_f2.hex_ad.Thm_MarshallHall_GeneralGrushko_removeEdgePath_read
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
    {x y : V} (p : @Quiver.Path V qV x y) :
    (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removePath e₀ ha hn p)) =
      (removePotential (v := v) L e₀ color x)⁻¹ *
        L.pathRead p *
        removePotential (v := v) L e₀ color y := by
  classical
  induction p with
  | nil =>
      simp only [removePath, BinaryLabelling.pathRead_nil,
        L.pathRead_nil]
      simp [mul_assoc]
  | @cons z y p e ih =>
      calc
        (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removeLabelling L e₀ ha hn color hmono) _ _
            (removePath e₀ ha hn (Path.cons p e))) =
          (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removeLabelling L e₀ ha hn color hmono) _ _
            (removePath e₀ ha hn p)) *
          (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removeLabelling L e₀ ha hn color hmono) _ _
            (removeEdgePath e₀ ha hn e)) := by
              rw [removePath]
              exact @BinaryLabelling.pathRead_comp G H (RemovedVertex v)
                _ _ (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
                (removeLabelling L e₀ ha hn color hmono) _ _
                (removePath e₀ ha hn p) _
                (removeEdgePath e₀ ha hn e)
        _ = ((removePotential (v := v) L e₀ color x)⁻¹ *
              L.pathRead p * removePotential (v := v) L e₀ color z) *
            ((removePotential (v := v) L e₀ color z)⁻¹ *
              separatedMap (L.label e) *
              removePotential (v := v) L e₀ color y) := by
              rw [ih, removeEdgePath_read L e₀ ha hn color hmono]
        _ = (removePotential (v := v) L e₀ color x)⁻¹ *
              L.pathRead (Path.cons p e) *
              removePotential (v := v) L e₀ color y := by
              rw [← Path.comp_toPath_eq_cons, L.pathRead_comp,
                L.pathRead_toPath]
              simp [mul_assoc]
end MarshallHall.GeneralGrushko
