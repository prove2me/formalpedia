-- Prove2me | solution 2 for UpperTheory.V.Alg.coeff_wcomp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:05.943873+00:00
-- url     : https://prove2.me/submissions/f4d59c84-e45a-4ada-a652-f5356bed4b6d

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries
open UpperTheory UpperTheory.V UpperTheory.V.Alg
attribute [instance] IsCO.complete IsCO.isLocalHom
variable (O : Type) [CommRing O] {σ X : Type} [AddCommGroup X] (wt : σ → X)
open Classical
theorem solution (j : X) (f : MvPowerSeries σ O) (n : σ →₀ ℕ) :
    coeff n (wcomp O wt j f) = if Finsupp.weight wt n = j then coeff n f else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
