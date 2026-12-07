-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.thetaBasic_eqv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:03.893551+00:00
-- url     : https://prove2.me/submissions/a886db81-f89f-4405-9799-0c463dfb95e9

import Mathlib
import Definitions.hex_95.hex_42.Def_Formalism_HermitianLattices_StatementTheta
import Definitions.hex_f4.hex_f9.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ThetaBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.K
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
theorem solution {K V : Type*} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [Module (NumberField.RingOfIntegers K) V]
    [IsScalarTower (NumberField.RingOfIntegers K) K V] (g : V ≃ₗ[K] V)
    (L : Submodule (NumberField.RingOfIntegers K) V) (x : L) :
    ((thetaBasic_eqv g L x : gmap g L) : V) = g x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
