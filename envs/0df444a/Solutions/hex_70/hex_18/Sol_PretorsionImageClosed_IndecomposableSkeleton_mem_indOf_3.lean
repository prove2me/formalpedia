-- Prove2me | solution 3 for PretorsionImageClosed.IndecomposableSkeleton.mem_indOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:31.63067+00:00
-- url     : https://prove2.me/submissions/48b1e51b-5ca4-46d4-8b6e-ab3e46c813a7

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
theorem solution {Z : Statement.Subcategory (FGModuleCat.{w} R)} {i : ι} :
    i ∈ σ.indOf Z ↔ Z.prop (σ.obj i) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold indOf; try unfold Z.prop; try unfold obj; first | tauto | simp_all | grind | aesop)
