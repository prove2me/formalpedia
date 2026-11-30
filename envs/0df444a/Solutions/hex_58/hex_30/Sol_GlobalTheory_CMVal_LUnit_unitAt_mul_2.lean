-- Prove2me | solution 2 for GlobalTheory.CMVal.LUnit.unitAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T17:11:52.852534+00:00
-- url     : https://prove2.me/submissions/c4a38b60-fe05-40a4-adef-628747b72970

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

theorem solution {l : ℕ} {a b : ℂ} (ha : UnitAt l a) (hb : UnitAt l b) : UnitAt l (a * b) := by
  obtain ⟨ha0, ⟨m, hm, hi⟩, ⟨m', hm', hi'⟩⟩ := ha
  obtain ⟨hb0, ⟨n, hn, hj⟩, ⟨n', hn', hj'⟩⟩ := hb
  refine ⟨mul_ne_zero ha0 hb0, ⟨m * n, Nat.Coprime.mul_left hm hn, ?_⟩, ⟨m' * n', Nat.Coprime.mul_left hm' hn', ?_⟩⟩
  · have e : ((m * n : ℕ) : ℂ) * (a * b) = ((m : ℂ) * a) * ((n : ℂ) * b) := by push_cast; ring
    rw [e]; exact hi.mul hj
  · have e : ((m' * n' : ℕ) : ℂ) * (a * b)⁻¹ = ((m' : ℂ) * a⁻¹) * ((n' : ℂ) * b⁻¹) := by
      push_cast; rw [mul_inv]; ring
    rw [e]; exact hi'.mul hj'

