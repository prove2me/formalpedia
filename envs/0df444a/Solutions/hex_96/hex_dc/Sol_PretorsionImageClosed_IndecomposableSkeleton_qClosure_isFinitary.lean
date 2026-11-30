-- Prove2me | solution 1 for PretorsionImageClosed.IndecomposableSkeleton.qClosure_isFinitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T03:56:39.551205+00:00
-- url     : https://prove2.me/submissions/bfb009b1-1210-4667-b0d2-934ef02a53e4

module
public import Mathlib.CategoryTheory.FintypeCat
public import Definitions.hex_22.hex_cd.Def_PretorsionImageClosed_ConvexGeometry_Basic
public import Definitions.hex_6e.hex_0d.Def_PretorsionImageClosed_IndecomposableClosures_Skeleton
public import Definitions.hex_9d.hex_37.Def_PretorsionImageClosed_IndecomposableClosures_Presentations
public import Theorems.hex_65.hex_1f.Thm_PretorsionImageClosed_IndecomposableSkeleton_qSet_finite_witness

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {ι : Type v} (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance]
  HasFiniteBiproducts.of_hasFiniteCoproducts
namespace PretorsionImageClosed.IndecomposableSkeleton
theorem _root_.solution : σ.qClosure.IsFinitary := by
  intro S j hj
  exact qSet_finite_witness σ hj
end PretorsionImageClosed.IndecomposableSkeleton
