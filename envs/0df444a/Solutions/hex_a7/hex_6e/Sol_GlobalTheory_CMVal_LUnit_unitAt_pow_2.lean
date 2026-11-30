-- Prove2me | solution 2 for GlobalTheory.CMVal.LUnit.unitAt_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T10:00:13.397067+00:00
-- url     : https://prove2.me/submissions/f7f84e04-d237-41ae-b65a-27fd081c6618

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LUnit

theorem solution {l : ℕ} {a : ℂ} (ha : UnitAt l a) (n : ℕ) : UnitAt l (a ^ n) := by
  obtain ⟨h0, ⟨m, hm, hi⟩, ⟨m', hm', hi'⟩⟩ := ha
  refine ⟨pow_ne_zero _ h0, ⟨m ^ n, Nat.Coprime.pow_left _ hm, ?_⟩, ⟨m' ^ n, Nat.Coprime.pow_left _ hm', ?_⟩⟩
  · have := hi.pow n
    push_cast; rwa [mul_pow] at this
  · have := hi'.pow n
    push_cast; rw [← inv_pow]; rwa [mul_pow] at this

