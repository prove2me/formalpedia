-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removedMarkedGraph_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:12.069344+00:00
-- url     : https://prove2.me/submissions/8c8eef6e-157f-4392-9f24-c6cc5045406f

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_76.hex_5f.Thm_MarshallHall_GeneralGrushko_removePath_read
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v)
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color) :
    (@MarkedBinaryGraph.read n G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removedMarkedGraph M hbase e₀ ha hn color hmono)) = M.read := by
  funext i
  change (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removeLabelling M.labeling e₀ ha hn color hmono) _ _
      (@Quiver.Path.cast (RemovedVertex v) (removeQuiver e₀ ha hn)
        _ _ _ _
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removePath e₀ ha hn (M.loops i)))) =
    M.labeling.pathRead (M.loops i)
  calc
    (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
        (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
        (removeLabelling M.labeling e₀ ha hn color hmono) _ _
        (@Quiver.Path.cast (RemovedVertex v) (removeQuiver e₀ ha hn)
          _ _ _ _
          (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
          (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
          (removePath e₀ ha hn (M.loops i)))) =
      (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
        (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
        (removeLabelling M.labeling e₀ ha hn color hmono) _ _
        (removePath e₀ ha hn (M.loops i))) :=
      @BinaryLabelling.pathRead_cast G H (RemovedVertex v) _ _
        (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
        (removeLabelling M.labeling e₀ ha hn color hmono) _ _ _ _
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removePath e₀ ha hn (M.loops i))
    _ = (removePotential (v := v) M.labeling e₀ color M.base)⁻¹ *
        M.labeling.pathRead (M.loops i) *
        removePotential (v := v) M.labeling e₀ color M.base :=
      removePath_read M.labeling e₀ ha hn color hmono (M.loops i)
    _ = M.labeling.pathRead (M.loops i) := by
      simp [removePotential_eq_one_of_ne M.labeling e₀ color hbase, mul_assoc]
end MarshallHall.GeneralGrushko
