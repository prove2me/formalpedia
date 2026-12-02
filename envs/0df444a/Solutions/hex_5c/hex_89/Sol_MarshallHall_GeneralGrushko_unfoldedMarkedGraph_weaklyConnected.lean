-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraph_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:49.99316+00:00
-- url     : https://prove2.me/submissions/25631ed0-7e73-4e4f-bebe-201539b5001f

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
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
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    (hconn : M.WeaklyConnected) :
    (@MarkedBinaryGraph.WeaklyConnected n G H
      (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraph M e₀ ha)) := by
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
  intro z
  cases z with
  | inl z =>
      obtain ⟨v, hv⟩ := z
      obtain ⟨p⟩ := hconn v
      have htarget :
          unfoldCanonical (allArrowSource e₀) v = Sum.inl ⟨v, hv⟩ := by
        dsimp [UnfoldVertex, unfoldCanonical]
        exact dif_neg hv
      refine ⟨@Prefunctor.mapPath (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)
        (Symmetrify (UnfoldVertex (allArrowSource e₀)))
        (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀))
        (@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀)) _ _ ?_⟩
      exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀)
          (unfoldCanonical (allArrowSource e₀) M.base)
          (unfoldCanonical (allArrowSource e₀) v)
          (unfoldOld (allArrowSource e₀))
          (Sum.inl ⟨v, hv⟩) hbase htarget
          (unfoldSymmLiftPath M.labeling e₀ p)
  | inr b =>
      cases b with
      | false =>
          refine ⟨@Prefunctor.mapPath (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)
            (Symmetrify (UnfoldVertex (allArrowSource e₀)))
            (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver M.labeling e₀))
            (@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver M.labeling e₀)) _ _
            (@Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver M.labeling e₀)
              (unfoldOld (allArrowSource e₀)))⟩
      | true =>
          refine ⟨@Prefunctor.mapPath (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)
            (Symmetrify (UnfoldVertex (allArrowSource e₀)))
            (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver M.labeling e₀))
            (@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver M.labeling e₀)) _ _
            (unfoldSwitchOldNew M.labeling e₀)⟩
end MarshallHall.GeneralGrushko
