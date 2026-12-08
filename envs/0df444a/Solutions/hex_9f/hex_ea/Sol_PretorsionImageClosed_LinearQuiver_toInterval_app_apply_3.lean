-- Prove2me | solution 3 for PretorsionImageClosed.LinearQuiver.toInterval_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:50:07.058844+00:00
-- url     : https://prove2.me/submissions/94d20721-dd07-4457-8022-32c7dacd2129

module
public import Definitions.hex_37.hex_4a.Def_PretorsionImageClosed_Biproducts_Basic
public import Definitions.hex_ac.hex_21.Def_PretorsionImageClosed_LinearQuiver_Hom
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Definitions.hex_2b.hex_9e.Def_PretorsionImageClosed_LinearQuiver_Decomposition
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}
variable (X : Statement.LinRep k n) (i₀ : Fin n) (v : X.obj i₀)
variable {X i₀ v} (d : Fin n)
variable (ℓ : Module.Dual k (X.obj d))
theorem solution (hfirst : ∀ i, i < i₀ → IsZero (X.obj i)) (j : Fin n) (x : X.obj j) :
    ((toInterval d ℓ hfirst).app j).hom.hom x = toIntervalLin (i₀ := i₀) d ℓ j x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
