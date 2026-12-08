-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.T0.KrullColonIdeal.mem_colonI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:27.46239+00:00
-- url     : https://prove2.me/submissions/40849586-b0d0-4fac-ab32-bdbf9f85b0cd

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold colonI; try unfold Ideal.span; first | tauto | simp_all | grind | aesop)
