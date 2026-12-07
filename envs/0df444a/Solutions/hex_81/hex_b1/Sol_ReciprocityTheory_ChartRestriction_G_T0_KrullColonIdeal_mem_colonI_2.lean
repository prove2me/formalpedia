-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.T0.KrullColonIdeal.mem_colonI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:40.682876+00:00
-- url     : https://prove2.me/submissions/03b0dbce-f806-4e2e-b071-ead237776805

import Mathlib
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open ReciprocityTheory.ChartRestriction.G.T0.KrullColonIdeal
variable {R : Type*} [CommRing R]
theorem solution {s c r : R} : r ∈ colonI s c ↔ r * c ∈ Ideal.span {s} := by 
  exact Iff.rfl
