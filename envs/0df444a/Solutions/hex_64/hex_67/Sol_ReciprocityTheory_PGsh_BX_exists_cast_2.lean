-- Prove2me | solution 2 for ReciprocityTheory.PGsh.BX.exists_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:45.841047+00:00
-- url     : https://prove2.me/submissions/26ec6488-01c9-48ae-b1d1-b5f0f0938a8b

import Definitions.hex_e9.hex_c0.Def_ReciprocityTheory_DualLattices_SqZeroOfSpan
import Definitions.hex_36.hex_a9.Def_ReciprocityTheory_DualLattices_InstAddCommMonoidFibreFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.BX
variable (B : BX R₀) {R : LAlg R₀}
theorem solution {x x' y y' : B.G R} (hx : x = x') (hy : y = y') (u : B.P R x y) :
    ∃ u' : B.P R x' y', HEq u' u := by 
  subst hx
  subst hy
  exact ⟨u, HEq.rfl⟩
