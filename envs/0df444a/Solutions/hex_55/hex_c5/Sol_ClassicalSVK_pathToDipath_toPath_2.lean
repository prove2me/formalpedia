-- Prove2me | solution 2 for ClassicalSVK.pathToDipath_toPath
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:49.481299+00:00
-- url     : https://prove2.me/submissions/8b3e78d9-3822-49bf-b30f-ee6d663d1e80

import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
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
theorem solution {x y : X} (p : Path x y) : (pathToDipath p).toPath = p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
