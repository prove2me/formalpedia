-- Prove2me | solution 3 for PretorsionImageClosed.IndecomposableSkeleton.addOf_prop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:13.121523+00:00
-- url     : https://prove2.me/submissions/9ec3f2d0-b2fa-4503-b542-36fc2ef91d49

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold addOf; try unfold prop; try unfold InAdd; first | tauto | simp_all | grind | aesop)
