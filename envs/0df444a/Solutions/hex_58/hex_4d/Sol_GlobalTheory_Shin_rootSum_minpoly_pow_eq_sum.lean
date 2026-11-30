-- Prove2me | solution 1 for GlobalTheory.Shin.rootSum_minpoly_pow_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:20.53839+00:00
-- url     : https://prove2.me/submissions/68c04198-cfdf-4a48-8b6f-fda73b706e25

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMinpolyPowEqSum
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_CuspGL_torus_minpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
namespace GlobalTheory.Shin
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (m l : ℕ)
    (α : AlgebraicClosure F), 0 < m → α ^ (Nat.card F ^ m - 1) = 1 →
    rootSum θ l (minpoly F α ^ (m / (minpoly F α).natDegree)) =
      ∑ a ∈ Finset.range m, θ α ^ (l * Nat.card F ^ a) := by
  intro F _ _ θ m l α hm hα
  rw [((GlobalTheory.CuspGL.torus_minpoly F θ m hm α hα).2.2 l)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_pow, ← pow_mul, mul_comm]
end GlobalTheory.Shin
