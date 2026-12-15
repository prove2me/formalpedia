-- Prove2me | solution 1 for Young.Hybrid.hBound_all_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:16.054253+00:00
-- url     : https://prove2.me/submissions/ced77de6-b8e9-4c98-925f-b6b77ddc907b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_3e.hex_c3.Thm_Young_Hybrid_youngBound_all_of_prim
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid



















/-! ### Transferring `H1` and `H2` -/









end Young.Hybrid



open Finset MeasureTheory Real
open Young
open Young.Hybrid

theorem solution {F : ℝ → ℕ → ℝ → ℝ → ℝ}
    (hF0 : ∀ Q k T N, 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → 0 ≤ F Q k T N)
    (hFm : ∀ Q j k T N, 1 ≤ Q → 1 ≤ j → j ≤ k → 1 ≤ T → 1 ≤ N → F Q j T N ≤ F Q k T N)
    (h : HBound primΘ F) : HBound allΘ F := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := h (ε / 2) (by positivity)
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨Cτ * C, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hX1, -, hkX, -, -⟩ := le_prod_facts hQ hk hT hN
  set X := Q * k * T * N with hXdef
  have hFk := hF0 Q k T N hQ hk hT hN
  have hX : ∀ j ∈ k.divisors,
      C * (Q * j * T * N) ^ (ε / 2) * F Q j T N ≤ C * X ^ (ε / 2) * F Q k T N := by
    intro j hj
    have hjk := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hj)
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hQj : Q * j * T * N ≤ X := by
      simp only [hXdef]
      gcongr
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC0) (hFm Q j k T N hQ hj1 hjk hT hN)
      (hF0 Q j T N hQ hj1 hT hN) (by positivity)
    exact rpow_le_rpow (by positivity) hQj (by positivity)
  refine youngBound_mono (youngBound_all_of_prim hk0
    (D := fun j ↦ C * (Q * j * T * N) ^ (ε / 2) * F Q j T N) ?_ ?_) ?_
  · intro j hj
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    have := hF0 Q j T N hQ hj1 hT hN
    positivity
  · intro j hj
    exact hC Q T N j hQ (Nat.pos_of_mem_divisors hj) hT hN
  · have hXX : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
      rw [← rpow_add (by linarith)]; ring_nf
    calc ∑ j ∈ k.divisors, C * (Q * j * T * N) ^ (ε / 2) * F Q j T N
        ≤ ∑ j ∈ k.divisors, C * X ^ (ε / 2) * F Q k T N := sum_le_sum hX
      _ = (#k.divisors : ℝ) * (C * X ^ (ε / 2) * F Q k T N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Cτ * (k : ℝ) ^ (ε / 2)) * (C * X ^ (ε / 2) * F Q k T N) :=
          mul_le_mul_of_nonneg_right (hτ k hk0) (by positivity)
      _ ≤ (Cτ * X ^ (ε / 2)) * (C * X ^ (ε / 2) * F Q k T N) := by
          gcongr
      _ = Cτ * C * X ^ ε * F Q k T N := by rw [hXX]; ring
