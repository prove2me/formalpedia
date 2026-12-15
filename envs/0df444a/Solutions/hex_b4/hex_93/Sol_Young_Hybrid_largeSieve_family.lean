-- Prove2me | solution 1 for Young.Hybrid.largeSieve_family
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:22.603204+00:00
-- url     : https://prove2.me/submissions/112feb0b-c1d9-4a48-882d-9846d2b4709d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Theorems.hex_fc.hex_89.Thm_ElliottHalberstam_largeSieve
import Theorems.hex_1c.hex_9e.Thm_Young_Hybrid_family_spaced
import Theorems.hex_42.hex_04.Thm_Young_Hybrid_sum_primitive_theta_le
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/









/-- The additive large sieve at the points `b/q − s/k`. -/
theorem largeSieve_familyPoints {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), ∑ b ∈ range q with Nat.Coprime b q,
      ∑ s ∈ range k, ‖∑ n ∈ range N, a n * eC ((M + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 ≤
      (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := largeSieve (familyPoint k) (familyIndex Q k) (δ := 1 / ((Q : ℝ) ^ 2 * k))
    (by positivity) (family_spaced hk) M N a
  rw [familyIndex, sum_sigma] at h
  simp_rw [sum_product] at h
  have e : (5 : ℝ) / (1 / ((Q : ℝ) ^ 2 * k)) = 5 * ((Q : ℝ) ^ 2 * k) := by field_simp
  rw [e] at h
  exact h

/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]







end zmod

/-! ### One modulus `q` -/









end Young.Hybrid



open Finset ElliottHalberstam
open Young
open Young.Hybrid

open scoped Classical in
/-- **The large sieve for the family `χθ`.** For `Q, k ≥ 1`,
`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n<N} a_n χ(M+n) θ(M+n)|²
  ≤ (4N + 5Q²k + 4) ∑_{n<N} |a_n|²`. -/
theorem solution {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hφk : (k.totient : ℝ) / k ≤ 1 := by
    rw [div_le_one hk0]; exact_mod_cast Nat.totient_le k
  have hφk0 : (0 : ℝ) ≤ (k.totient : ℝ) / k := by positivity
  have hS : 0 ≤ ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
      ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
    positivity
  calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (k.totient : ℝ) / k *
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
        refine sum_le_sum fun q hq ↦ ?_
        have hq1 : 1 ≤ q := (mem_Icc.1 (mem_filter.1 hq).1).1
        have : NeZero q := ⟨by omega⟩
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
        have h := sum_primitive_theta_le (q := q) (k := k) M N a
        rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
        calc _ ≤ _ := h
          _ = _ := by ring
    _ = (k.totient : ℝ) / k * ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
        rw [mul_sum]
    _ ≤ 1 * ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hφk hS
    _ ≤ _ := by rw [one_mul]; exact largeSieve_familyPoints hQ hk M N a
