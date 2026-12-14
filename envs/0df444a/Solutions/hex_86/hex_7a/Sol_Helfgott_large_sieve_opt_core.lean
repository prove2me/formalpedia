-- Prove2me | solution 1 for Helfgott.large_sieve_opt_core
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T01:29:05.549097+00:00
-- url     : https://prove2.me/submissions/14e500d0-a423-4dae-87ce-248dfdf138e0

import Mathlib
import Theorems.hex_89.hex_40.Thm_Helfgott_large_sieve_opt2_book
open Real Finset
open scoped BigOperators Classical

namespace Helfgott

theorem large_sieve_opt_core {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [Helfgott.ebook] using Helfgott.large_sieve_opt2_book s α hδ hδ1 hsep M N a

end Helfgott

theorem solution {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 :=
  Helfgott.large_sieve_opt_core s α hδ hδ1 hsep M N a
