-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraph_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:04.072535+00:00
-- url     : https://prove2.me/submissions/a57bfdc5-11be-4861-8f20-f75c5e100de8

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_22.hex_1f.Thm_MarshallHall_GeneralGrushko_unfoldLiftPath_read
import Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base) (i : Fin n) :
    (@MarkedBinaryGraph.read n G H (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraph M e₀ ha)) i = M.read i := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  have hbase :
      unfoldCanonical (allArrowSource e₀) M.base =
        unfoldOld (allArrowSource e₀) := by
    calc
      unfoldCanonical (allArrowSource e₀) M.base =
          unfoldCanonical (allArrowSource e₀) (allArrowSource e₀) :=
        congrArg (unfoldCanonical (allArrowSource e₀)) ha.symm
      _ = unfoldOld (allArrowSource e₀) :=
        unfoldCanonical_eq_old (allArrowSource e₀)
  change (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldLabelling M.labeling e₀) _ _
      ((unfoldedMarkedGraph M e₀ ha).loops i)) =
    M.labeling.pathRead (M.loops i)
  change (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldLabelling M.labeling e₀) _ _
      (@Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)
        (unfoldCanonical (allArrowSource e₀) M.base)
        (unfoldCanonical (allArrowSource e₀) M.base)
        (unfoldOld (allArrowSource e₀))
        (unfoldOld (allArrowSource e₀)) hbase hbase
        (unfoldLiftPath M.labeling e₀ (M.loops i)))) =
    M.labeling.pathRead (M.loops i)
  rw [BinaryLabelling.pathRead_cast, unfoldLiftPath_read]
end MarshallHall.GeneralGrushko
