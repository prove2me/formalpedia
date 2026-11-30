-- Prove2me | solution 1 for GlobalTheory.WittIntegrality.mem_of_mul_p_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T22:17:57.903694+00:00
-- url     : https://prove2.me/submissions/2f307b1f-e6c0-48a3-a54e-0df77344b441

import Mathlib
import Definitions.hex_ea.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittMatrixCoeffMemOfFrobenius
import Theorems.hex_d9.hex_15.Thm_GlobalTheory_WittIntegrality_mem_of_pow_mem
import Theorems.hex_56.hex_a6.Thm_GlobalTheory_WittIntegrality_mem_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory
open GlobalTheory.WittIntegrality
open WittVector
variable {C : Type} [Field C] (A : ValuationSubring C)
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable [CharP C p]
namespace GlobalTheory.WittIntegrality
theorem _root_.solution {x : WittVector p C} (hx : x * (p : WittVector p C) ∈ S A p) :
    x ∈ S A p := by
  rw [mem_S] at hx ⊢
  intro k
  have := hx (k + 1)
  rw [mul_charP_coeff_succ] at this
  exact mem_of_pow_mem A hp.out.one_lt.le this
end GlobalTheory.WittIntegrality
