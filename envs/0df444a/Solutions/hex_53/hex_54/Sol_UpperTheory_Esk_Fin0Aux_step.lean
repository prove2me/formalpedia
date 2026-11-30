-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:14:48.026633+00:00
-- url     : https://prove2.me/submissions/3c36ac35-ca16-4167-ac87-4c36502e726f

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
import Theorems.hex_7e.hex_ad.Thm_UpperTheory_Esk_Fin0Aux_nat_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution (ν : Valuation ℂ ℝ≥0) (l : ℕ) (hl : l.Prime) (y : ℂ) (hy : ν y ≤ 1) :
    ν ((1 + y) ^ l - 1) ≤ max (ν (l : ℂ)) (ν y) * ν y := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have e : (1 + y) ^ (m + 2) - 1 =
      ∑ k ∈ Finset.range (m + 1), y ^ (k + 1) * ((m + 2).choose (k + 1) : ℂ) + y ^ (m + 2) := by
    rw [add_comm (1 : ℂ) y, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    ring
  rw [e]
  apply Valuation.map_add_le
  · apply Valuation.map_sum_le
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨q, hq⟩ := hl.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    rw [Valuation.map_mul, hq, Nat.cast_mul, Valuation.map_mul, Valuation.map_pow]
    have h1 : ν y ^ (k + 1) ≤ ν y := by
      rw [pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hy)
    have h2 := nat_le_one ν q
    calc ν y ^ (k + 1) * (ν ((m + 2 : ℕ) : ℂ) * ν (q : ℂ)) ≤ ν y * (ν ((m + 2 : ℕ) : ℂ) * 1) := by gcongr
      _ ≤ max (ν ((m + 2 : ℕ) : ℂ)) (ν y) * ν y := by
          rw [mul_one, mul_comm]; gcongr; exact le_max_left _ _
  · rw [Valuation.map_pow]
    calc ν y ^ (m + 2) ≤ ν y ^ 2 := pow_le_pow_of_le_one zero_le hy (by omega)
      _ = ν y * ν y := sq _
      _ ≤ _ := by gcongr; exact le_max_right _ _
end UpperTheory.Esk.Fin0Aux
