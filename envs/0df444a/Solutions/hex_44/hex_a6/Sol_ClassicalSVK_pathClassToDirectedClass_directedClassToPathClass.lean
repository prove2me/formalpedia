-- Prove2me | solution 1 for ClassicalSVK.pathClassToDirectedClass_directedClassToPathClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:54:56.067057+00:00
-- url     : https://prove2.me/submissions/934d4cdd-b65e-41f0-9945-ee2d6a549f10

import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
attribute [local instance_reducible] DirectedSpace.Preorder
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_24
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_25
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_26
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_27
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
namespace ClassicalSVK
theorem _root_.solution {x y : X}
    (f : Dipath.Dihomotopic.Quotient x y) :
    pathClassToDirectedClass (directedClassToPathClass f) = f := by
  refine Quotient.inductionOn f ?_
  intro p
  change (⟦pathToDipath p.toPath⟧ : Dipath.Dihomotopic.Quotient x y) = ⟦p⟧
  have hp : pathToDipath p.toPath = p := by
    apply Dipath.ext
    funext t
    rfl
  rw [hp]
end ClassicalSVK
