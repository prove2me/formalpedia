-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_removed_of_unfold_fold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:59.82116+00:00
-- url     : https://prove2.me/submissions/16f4a431-19f6-4b3a-ba22-55c116552991

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Theorems.hex_48.hex_5e.Thm_MarshallHall_GeneralGrushko_exists_removed_marked_graph_of_connected
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_ff.hex_19.Thm_MarshallHall_GeneralGrushko_foldAllArrow_card_le_euler
import Theorems.hex_23.hex_6c.Thm_MarshallHall_GeneralGrushko_fold_allArrow_reverse_ne
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_b4.hex_49.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_old
import Theorems.hex_a7.hex_28.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_vertexAt_of_ne_source
import Theorems.hex_49.hex_bc.Thm_MarshallHall_GeneralGrushko_unfoldOld_ne_new
import Theorems.hex_99.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldVertexAt_of_ne
import Theorems.hex_3a.hex_d5.Thm_MarshallHall_GeneralGrushko_unfold_allArrow_reverse_ne
import Theorems.hex_56.hex_a9.Thm_MarshallHall_GeneralGrushko_unfold_euler_bound
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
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
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    {b : Symmetrify V}
    (hb : (show V from b) ≠ allArrowSource e₀)
    (e₁ : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀))
    (hcard₁ :
      Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀))) <
        Fintype.card (UnfoldVertex (allArrowSource e₀)))
    (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
      unfoldVertexFintype (allArrowSource e₀)
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver M.labeling e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse M.labeling e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) :
        Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype M.labeling e₀ x y
    letI : Fintype (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
      foldVertexFintype (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀))
    letI : Quiver (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
      foldQuiver e₁
    letI : HasInvolutiveReverse (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
      foldHasReverse e₁
    letI (x y : foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :
      Fintype (x ⟶ y) :=
      foldQuiverHomFintype e₁ x y
    ∀ (ha₁ : allArrowSource e₁ = unfoldNew (allArrowSource e₀))
    (q₁ : @Quiver.Path
      (Symmetrify (UnfoldVertex (allArrowSource e₀)))
      (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀))
      ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)).obj (allArrowTarget e₁))
      ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)).obj
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀))))
    (hq₁ : foldSymmPathAvoid (qV := unfoldQuiver M.labeling e₀)
      e₁ q₁),
    let N : MarkedBinaryGraph (G := G) (H := H)
        (V := foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀))) n :=
      foldedMarkedGraphSymm
        (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁
    let hab : unfoldNew (allArrowSource e₀) ≠
        unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀) :=
      unfoldNew_ne_vertexAt_of_ne_source M.labeling e₀ hb
    let holdb : unfoldOld (allArrowSource e₀) ≠
        unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀) := by
      rw [unfoldVertexAt_of_ne M.labeling (show V from b)
        (unfoldEdgeColor M.labeling e₀) hb]
      intro h
      cases h
    let hbaseN : N.base ≠ foldVertexMk (unfoldOld (allArrowSource e₀)) := by
      dsimp [N]
      intro h
      apply unfoldNew_ne_old (allArrowSource e₀)
      exact foldVertexMk_eq_of_not_eq h
        (unfoldOld_ne_new (allArrowSource e₀)) holdb
    let hmonoN : MonochromaticVertex N.labeling
        (foldVertexMk (unfoldOld (allArrowSource e₀)))
        (unfoldEdgeColor M.labeling e₀) := by
      intro e he
      dsimp [N]
      exact foldedUnfoldOld_incident_color M e₀ ha hb e₁ e he
    let hfreeU : ∀ e : @AllArrow (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀), allArrowReverse e ≠ e :=
      unfold_allArrow_reverse_ne M.labeling e₀ hfree
    let hfreeN : ReverseFree (V :=
        foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
      fold_allArrow_reverse_ne e₁ hfreeU
    let hEulerU :
        Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀)) ≤
          2 * (n + Fintype.card (UnfoldVertex (allArrowSource e₀)) - 1) :=
      unfold_euler_bound M.labeling e₀ hEuler
    let hEulerN :
        Fintype.card (@AllArrow
          (foldVertex (unfoldNew (allArrowSource e₀))
            (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
              (show V from b) (unfoldEdgeColor M.labeling e₀)))
          (foldQuiver e₁)) ≤
          2 * (n + Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
            (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
              (show V from b) (unfoldEdgeColor M.labeling e₀)) ) - 1) :=
      foldAllArrow_card_le_euler e₁ hab hfreeU hEulerU
    ∀ (hgen₁ :
      @MarkedBinaryGraph.IsGenerating n G H
        (foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀))) _ _
        (foldQuiver e₁) (foldHasReverse e₁) N)
    (hconn₁ :
      @MarkedBinaryGraph.WeaklyConnected n G H
        (foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀))) _ _
        (foldQuiver e₁) (foldHasReverse e₁) N),
      HasRemovedMarkedGraph N hbaseN (unfoldEdgeColor M.labeling e₀)
        hmonoN hgen₁ hconn₁ hfreeN hEulerN := by
  letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
    unfoldVertexFintype (allArrowSource e₀)
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) :
      Fintype (x ⟶ y) :=
    unfoldQuiverHomFintype M.labeling e₀ x y
  letI : Fintype (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
    foldVertexFintype (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))
  letI : Quiver (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
    foldQuiver e₁
  letI : HasInvolutiveReverse (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
    foldHasReverse e₁
  letI (x y : foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀))) :
      Fintype (x ⟶ y) :=
    foldQuiverHomFintype e₁ x y
  intro ha₁ q₁ hq₁
  dsimp only
  let N : MarkedBinaryGraph (G := G) (H := H)
      (V := foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀))) n :=
    foldedMarkedGraphSymm
      (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁
  let hab : unfoldNew (allArrowSource e₀) ≠
      unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀) :=
    unfoldNew_ne_vertexAt_of_ne_source M.labeling e₀ hb
  let holdb : unfoldOld (allArrowSource e₀) ≠
      unfoldVertexAt M.labeling (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor M.labeling e₀) := by
    rw [unfoldVertexAt_of_ne M.labeling (show V from b)
      (unfoldEdgeColor M.labeling e₀) hb]
    dsimp [UnfoldVertex, unfoldOld]
    intro h
    cases h
  let hbaseN : N.base ≠ foldVertexMk (unfoldOld (allArrowSource e₀)) := by
    dsimp [N]
    intro h
    apply unfoldNew_ne_old (allArrowSource e₀)
    exact foldVertexMk_eq_of_not_eq h
      (unfoldOld_ne_new (allArrowSource e₀)) holdb
  let hmonoN : MonochromaticVertex N.labeling
      (foldVertexMk (unfoldOld (allArrowSource e₀)))
      (unfoldEdgeColor M.labeling e₀) := by
    intro e he
    dsimp [N]
    exact foldedUnfoldOld_incident_color M e₀ ha hb e₁ e he
  let hfreeU : ∀ e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀), allArrowReverse e ≠ e :=
    unfold_allArrow_reverse_ne M.labeling e₀ hfree
  let hfreeN : ReverseFree (V :=
      foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀))) :=
    fold_allArrow_reverse_ne e₁ hfreeU
  let hEulerU :
      Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)) ≤
        2 * (n + Fintype.card (UnfoldVertex (allArrowSource e₀)) - 1) :=
    unfold_euler_bound M.labeling e₀ hEuler
  let hEulerN :
      Fintype.card (@AllArrow
        (foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀)))
        (foldQuiver e₁)) ≤
        2 * (n + Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
            (show V from b) (unfoldEdgeColor M.labeling e₀)) ) - 1) :=
    foldAllArrow_card_le_euler e₁ hab hfreeU hEulerU
  intro hgen₁ hconn₁
  exact exists_removed_marked_graph_of_connected N hbaseN
    (unfoldEdgeColor M.labeling e₀) hmonoN hgen₁ hconn₁ hfreeN hEulerN
end MarshallHall.GeneralGrushko
