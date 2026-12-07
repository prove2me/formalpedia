-- Prove2me | solution 2 for GlobalTheory.EtC.cpow_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:12.289304+00:00
-- url     : https://prove2.me/submissions/6a6b0193-19e7-4646-9ee0-94ef1678bb78

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
theorem solution (q : ℕ) {E : Spc} (x : Ht q E 2 1) (k : ℕ) :
    cpow q x (k + 1) = (cup q (cpow q x k) x).cast (by push_cast; ring) (by push_cast; ring) := by 
  rfl
