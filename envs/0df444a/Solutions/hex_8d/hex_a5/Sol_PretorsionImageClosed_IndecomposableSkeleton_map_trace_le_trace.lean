-- Prove2me | solution 1 for PretorsionImageClosed.IndecomposableSkeleton.map_trace_le_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:00:25.660198+00:00
-- url     : https://prove2.me/submissions/ec78b152-c170-4384-88e8-c0996e793944

module
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Definitions.hex_9d.hex_37.Def_PretorsionImageClosed_IndecomposableClosures_Presentations
public import Definitions.hex_f5.hex_5d.Def_PretorsionImageClosed_Modules_FiniteModules
public import Definitions.hex_77.hex_8d.Def_PretorsionImageClosed_IndecomposableClosures_ModuleTraces
public import Theorems.hex_4f.hex_a8.Thm_PretorsionImageClosed_IndecomposableSkeleton_range_le_trace
public import Theorems.hex_59.hex_68.Thm_PretorsionImageClosed_IndecomposableSkeleton_trace_empty
public import Theorems.hex_72.hex_d6.Thm_PretorsionImageClosed_IndecomposableSkeleton_reject_empty
public import Theorems.hex_35.hex_bc.Thm_PretorsionImageClosed_IndecomposableSkeleton_qSet_empty
public import Theorems.hex_be.hex_d0.Thm_PretorsionImageClosed_IndecomposableSkeleton_sSet_empty
public import Theorems.hex_d8.hex_06.Thm_PretorsionImageClosed_IndecomposableSkeleton_mem_qClosure_iff_inFac
public import Theorems.hex_d5.hex_51.Thm_PretorsionImageClosed_IndecomposableSkeleton_mem_sClosure_iff_inSub
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.trace_empty
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.reject_empty
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.qSet_empty
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.sSet_empty
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.mem_qClosure_iff_inFac
attribute [local simp] PretorsionImageClosed.IndecomposableSkeleton.mem_sClosure_iff_inSub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {ι : Type v} (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance]
  HasFiniteBiproducts.of_hasFiniteCoproducts
namespace PretorsionImageClosed.IndecomposableSkeleton
theorem _root_.solution {S : Set ι}
    {X Y : FGModuleCat.{w} R} (f : X ⟶ Y) :
    Submodule.map f.hom.hom (σ.trace S X) ≤ σ.trace S Y := by
  rw [trace, Submodule.map_iSup]
  apply iSup_le
  intro g
  let h : σ.SelectedMapTo S Y :=
    { index := g.index
      label := g.label
      mem := g.mem
      map := g.map ≫ f }
  have hrange := range_le_trace σ h
  rw [← LinearMap.range_comp]
  simpa only [h, FGModuleCat.hom_hom_comp] using hrange
end PretorsionImageClosed.IndecomposableSkeleton
