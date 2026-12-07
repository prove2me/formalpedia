-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Chart.pt_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:43:45.367487+00:00
-- url     : https://prove2.me/submissions/b3a197d6-0923-4a44-831e-8e74b3c75149

import Mathlib
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R₀ : Type} [CommRing R₀]
variable (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G]
variable {G}
theorem solution (C : Chart G) {P : Type} [CommRing P] [Algebra R₀ P] (h : Γ(G.left, C.U) →ₐ[R₀] P) :
    (pt C h).left = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ C.hU.fromSpec := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
