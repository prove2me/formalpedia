-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht.coord_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:42:29.492347+00:00
-- url     : https://prove2.me/submissions/633342d8-b8f3-403e-91d3-3e5c4ac14048

import Mathlib
import Definitions.hex_fc.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_SplitTori_SplitTorusIsCommMonObjSt
import Definitions.hex_f0.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsaRos
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open AddMonoidAlgebra
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
variable {S : Scheme.{u}}
theorem solution {Z W : Over S} {Y : Type u} [AddCommGroup Y] (h : W ⟶ Z)
    (g : Z ⟶ splitTorus S Y) : coord (h ≫ g) = coord g ≫ h.left.appTop := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
