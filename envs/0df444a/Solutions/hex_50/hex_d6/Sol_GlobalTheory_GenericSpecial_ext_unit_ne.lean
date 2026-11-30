-- Prove2me | solution 1 for GlobalTheory.GenericSpecial.ext_unit_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:33.362407+00:00
-- url     : https://prove2.me/submissions/7f84752b-b7da-417a-8fe6-8370498d62db

import Mathlib
import Definitions.hex_d0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimensionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebraStatement
import Definitions.hex_f6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsMemSubalgebraOfFiniteTypeAlgebraStatement
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemMaximalPowOfJetsVanishStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialiseGenericSolutionAlmostAllPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.GenericSpecial
namespace GlobalTheory.GenericSpecial
theorem _root_.solution {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (S : Subalgebra k R) (L : R →ₗ[k] k) (hone : L 1 = 1)
    (hmul : ∀ x ∈ S, ∀ z ∈ S, L (x * z) = L x * L z) (x : R) (hx : x ∈ S) (hu : IsUnit x)
    (hi : Ring.inverse x ∈ S) : L x ≠ 0 := by
  intro h
  have e := hmul x hx _ hi
  rw [Ring.mul_inverse_cancel x hu, hone, h, zero_mul] at e
  exact one_ne_zero e
end GlobalTheory.GenericSpecial
