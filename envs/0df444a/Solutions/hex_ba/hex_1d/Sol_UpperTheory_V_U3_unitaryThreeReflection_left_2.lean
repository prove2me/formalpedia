-- Prove2me | solution 2 for UpperTheory.V.U3.unitaryThreeReflection_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:42.426477+00:00
-- url     : https://prove2.me/submissions/c7d2d235-1865-44dd-91d1-873f1765160b

import Mathlib
import Definitions.hex_2d.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnitaryThreeReflectionRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix
variable {R : Type*} [CommRing R]
variable {G : Type*} [Group G]
theorem solution (η : G →* ℤˣ) (Ψ : G →* Rˣ) (g : G) : (r0 η Ψ g).left = tor R (Ψ g) := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
