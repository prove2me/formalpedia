-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.SchemeFrobenius.absoluteFrobenius_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:00.777062+00:00
-- url     : https://prove2.me/submissions/7f0543f1-e299-4f9d-8a81-718e48069dea

import Definitions.hex_ea.hex_fe.Def_QEC_Coding_AlgebraicGeometry_Schemes_PrimeAlgebraFrobenius
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Geometry.RingedSpace.Stalks
import Definitions.hex_a7.hex_d9.Def_QEC_Coding_AlgebraicGeometry_Schemes_AbsoluteFrobenius
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.SchemeFrobenius
noncomputable section
open QEC.Coding.AlgebraicGeometry.PrimeFrobenius
variable (p : ℕ) [Fact p.Prime] (X : Scheme) (f : X ⟶ Spec (.of (ZMod p)))
theorem solution (U : X.Opens) (s : Γ(X, U)) :
    (absoluteFrobenius p X f).app U s = s^p := by 
  rfl
