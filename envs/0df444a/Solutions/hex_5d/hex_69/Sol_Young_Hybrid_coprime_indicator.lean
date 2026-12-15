-- Prove2me | solution 1 for Young.Hybrid.coprime_indicator
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:52.630676+00:00
-- url     : https://prove2.me/submissions/ce3cbfff-c1ff-46ca-a0af-55fb27074826

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_2e.hex_8b.Thm_Young_Hybrid_sum_moebius_divisors_eq
import Mathlib

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



















variable {Θ : ThetaSel}









end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid

open scoped Classical in
/-- Möbius detection of `(m, n) = 1`, with `e` running over `0 ≤ e ≤ B`, `1 ≤ m ≤ B`. -/
theorem solution {m n B : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) :
    ∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ m then 1 else 0) * (if e ∣ n then 1 else 0)) =
      if Nat.Coprime m n then 1 else 0 := by
  have hg : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hs : (range (B + 1)).filter (fun e ↦ e ∣ m ∧ e ∣ n) = (Nat.gcd m n).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hg⟩
    · rintro ⟨h, -⟩
      refine ⟨?_, h⟩
      have := Nat.le_of_dvd (by omega) h.1
      omega
  calc ∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ m then 1 else 0) * (if e ∣ n then 1 else 0))
      = ∑ e ∈ range (B + 1), if e ∣ m ∧ e ∣ n then (μ e : ℂ) else 0 :=
        sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all
    _ = ∑ e ∈ (Nat.gcd m n).divisors, (μ e : ℂ) := by rw [← sum_filter, hs]
    _ = _ := by
        rw [sum_moebius_divisors_eq]
