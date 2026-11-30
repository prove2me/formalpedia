-- Prove2me | solution 1 for Reformulated.AutPerF.derivative_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:22.829791+00:00
-- url     : https://prove2.me/submissions/211dea46-06c1-49e7-a0b0-93e741b52a16

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {A : Type u} [CommRing A]
namespace Reformulated.AutPerF
theorem _root_.solution (h : ∀ n : ℕ, IsUnit ((n : A) + 1)) :
    Function.Surjective (Polynomial.derivative : Polynomial A → Polynomial A) := by
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', map_add _ _ _⟩
  | monomial n a =>
    obtain ⟨b, hb⟩ := (h n).exists_left_inv
    refine ⟨Polynomial.monomial (n + 1) (a * b), ?_⟩
    rw [Polynomial.derivative_monomial_succ, mul_assoc, hb, mul_one]
end Reformulated.AutPerF
