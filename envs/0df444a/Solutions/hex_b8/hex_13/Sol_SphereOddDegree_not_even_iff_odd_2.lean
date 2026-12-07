-- Prove2me | solution 2 for SphereOddDegree.not_even_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.386755+00:00
-- url     : https://prove2.me/submissions/9992cebf-62ec-4438-b438-bb464db7f46d

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (z : ℤ) : ¬ Even z ↔ Odd z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
