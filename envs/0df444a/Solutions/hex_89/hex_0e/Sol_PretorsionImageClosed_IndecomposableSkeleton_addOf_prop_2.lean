-- Prove2me | solution 2 for PretorsionImageClosed.IndecomposableSkeleton.addOf_prop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:42.018196+00:00
-- url     : https://prove2.me/submissions/ed393e09-396b-4843-aa4d-430280d925a9

module
public import Definitions.hex_8b.hex_4f.Def_PretorsionImageClosed_IndecomposableClosures_SplitInjective
public import Definitions.hex_f6.hex_94.Def_PretorsionImageClosed_Subcategories_Biproducts
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Definitions.hex_66.hex_a2.Def_PretorsionImageClosed_IndecomposableClosures_Subcategories
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R] {ι : Type v}
  (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
theorem solution {S : Set ι} {X : FGModuleCat.{w} R} : (σ.addOf S).prop X ↔ σ.InAdd S X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
