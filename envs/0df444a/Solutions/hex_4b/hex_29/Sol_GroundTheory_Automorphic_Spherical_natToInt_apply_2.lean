-- Prove2me | solution 2 for GroundTheory.Automorphic.Spherical.natToInt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:20.278907+00:00
-- url     : https://prove2.me/submissions/69a83bc3-5b1f-4cef-b6f1-d6e7976c00d0

import Mathlib
import Definitions.hex_a2.hex_c8.Def_GroundTheory_AutomorphicForms_SphericalLaurent
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open AddMonoidAlgebra MvPolynomial
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
theorem solution (s : Fin n →₀ ℕ) (i : Fin n) : natToInt s i = s i := by 
  rfl
