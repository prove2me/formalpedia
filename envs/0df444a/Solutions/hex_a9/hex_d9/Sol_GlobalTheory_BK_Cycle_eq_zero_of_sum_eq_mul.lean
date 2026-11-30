-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.eq_zero_of_sum_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:56:18.851031+00:00
-- url     : https://prove2.me/submissions/c52b3cdb-75a9-4b7e-a8e8-dbb4bde40f96

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {a l : ℕ} [NeZero a] (hl : 1 < l) (d : ZMod a → ℕ)
    (h : ∑ τ, d τ = l * ∑ τ, d τ) (τ : ZMod a) : d τ = 0 := by
  have hS : ∑ σ, d σ = 0 := by
    have h2 : 2 * ∑ σ, d σ ≤ l * ∑ σ, d σ := Nat.mul_le_mul hl le_rfl
    rw [← h] at h2
    omega
  exact Finset.sum_eq_zero_iff.mp hS τ (Finset.mem_univ τ)
end GlobalTheory.BK.Cycle
