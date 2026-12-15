-- Prove2me | solution 1 for Erdos881.order_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:26.500272+00:00
-- url     : https://prove2.me/submissions/202b981d-06af-4ac2-b531-a22687a49e88

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

section
open Filter

namespace Erdos881

lemma isAsymptoticAddBasisOfOrder_iff {A : Set ℕ} {k : ℕ} :
    IsAsymptoticAddBasisOfOrder A k ↔ ∃ N, ∀ n, N ≤ n → IsSumOf A k n := by
  rw [IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, eventually_atTop]

end Erdos881
end

open Filter
open Erdos881
theorem solution (A : Set ℕ) (hA : IsAsymptoticAddBasisOfOrder A 1) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) 2 := by
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  have memA : ∀ n, N ≤ n → n ∈ A := by
    intro n hn
    obtain ⟨f, hf, hsum⟩ := hN n hn
    simpa [← hsum] using hf 0
  refine ⟨{n | N ≤ n ∧ n % 4 = 0}, fun n hn => memA n hn.1, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun a => ⟨4 * (a + N + 1), ⟨by omega, by omega⟩, ?_⟩
    omega
  · refine isAsymptoticAddBasisOfOrder_iff.2 ⟨6 * N + 4, fun n hn => ?_⟩
    have good : ∀ x, N ≤ x → x % 4 ≠ 0 → x ∈ A \ {n | N ≤ n ∧ n % 4 = 0} :=
      fun x hx h4 => ⟨memA x hx, fun h => h4 h.2⟩
    have pair : ∀ x y, x + y = n → x ∈ A \ {n | N ≤ n ∧ n % 4 = 0} →
        y ∈ A \ {n | N ≤ n ∧ n % 4 = 0} → IsSumOf (A \ {n | N ≤ n ∧ n % 4 = 0}) 2 n := by
      intro x y hxy hx hy
      refine ⟨![x, y], fun i => ?_, by simpa using hxy⟩
      fin_cases i
      · exact hx
      · exact hy
    by_cases h : (n - (4 * N + 1)) % 4 = 0
    · exact pair (4 * N + 2) (n - (4 * N + 2)) (by omega) (good _ (by omega) (by omega))
        (good _ (by omega) (by omega))
    · exact pair (4 * N + 1) (n - (4 * N + 1)) (by omega) (good _ (by omega) (by omega))
        (good _ (by omega) h)
