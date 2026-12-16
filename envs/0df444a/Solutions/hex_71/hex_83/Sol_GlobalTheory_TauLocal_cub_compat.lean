-- Prove2me | solution 1 for GlobalTheory.TauLocal.cub_compat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:36:08.544136+00:00
-- url     : https://prove2.me/submissions/1aa43cb8-2032-4567-8a2c-b6bddc639fc2

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]
theorem _root_.solution (θ : X → X → X → U) (s01 : ∀ x y z, θ x y z = θ y x z) (s12 : ∀ x y z, θ x y z = θ x z y)
    (coc : ∀ x x' x'' y, θ (x + x') x'' y * θ x x' y = θ x (x' + x'') y * θ x' x'' y) (x x' y y' : X) :
    θ (x + x') y y' * θ x x' y' * θ x x' y = θ x x' (y + y') * θ x y y' * θ x' y y' := by
  have h1 := coc x x' y y'
  have h2 := coc x' y y' x
  rw [s12 (x' + y) y' x, s01 (x' + y) x y', s12 x' y x, s01 x' x y, s12 x' (y + y') x,
    s01 x' x (y + y'), s12 y y' x, s01 y x y'] at h2
  calc θ (x + x') y y' * θ x x' y' * θ x x' y = θ x (x' + y) y' * θ x' y y' * θ x x' y := by rw [h1]
    _ = (θ x (x' + y) y' * θ x x' y) * θ x' y y' := by ac_rfl
    _ = θ x x' (y + y') * θ x y y' * θ x' y y' := by rw [h2]
