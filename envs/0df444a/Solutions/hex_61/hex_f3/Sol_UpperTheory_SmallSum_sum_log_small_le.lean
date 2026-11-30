-- Prove2me | solution 1 for UpperTheory.SmallSum.sum_log_small_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:10:59.372936+00:00
-- url     : https://prove2.me/submissions/9e20b60a-b689-485b-98fd-bbfb0d27b6a9

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Theorems.hex_d8.hex_fc.Thm_UpperTheory_SmallSum_sum_log_le_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset
namespace UpperTheory.SmallSum
theorem _root_.solution {Q : ℕ} (hQ : Q ≠ 0) (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l ≤ Real.log Q + 2 := by
  classical
  have hsub : T ⊆ insert 3 (T.erase 3) := by
    intro l hl
    by_cases h : l = 3
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hl⟩)
  have h1 : ∑ l ∈ T, Real.log l ≤ ∑ l ∈ insert 3 (T.erase 3), Real.log l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => Real.log_natCast_nonneg l)
  rw [Finset.sum_insert (Finset.notMem_erase 3 T)] at h1
  have h2 : ∑ l ∈ T.erase 3, Real.log l ≤ Real.log Q := by
    apply sum_log_le_of_dvd hQ
    intro l hl
    obtain ⟨hl3, hlT⟩ := Finset.mem_erase.mp hl
    rcases hT l hlT with h | h
    · exact ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩
    · exact absurd h hl3
  have h3 : Real.log ((3 : ℕ) : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := ((3 : ℕ) : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  linarith
end UpperTheory.SmallSum
