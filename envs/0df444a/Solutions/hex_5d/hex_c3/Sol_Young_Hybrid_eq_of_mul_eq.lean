-- Prove2me | solution 1 for Young.Hybrid.eq_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:55.685491+00:00
-- url     : https://prove2.me/submissions/5619be22-54f3-4cc0-951d-bb808ad6f8fc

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
import Mathlib

/-!
# Orthogonality and the diagonal (first steps of Young's Proposition 5.5)

* `sum_char_mul_conj`: `∑_{ψ mod m} ψ(u) \bar ψ(v) = φ(m) 1[(v, m) = 1, u ≡ v (mod m)]`.
* `sum_norm_sq_lam1`: expanding `∑_{ψ mod m} |∑ α_{a,b} λ_{ψ,t}(a, b)|²` by orthogonality, which
  leaves the pairs with `a₁b₂ ≡ a₂b₁ (mod m)`, weighted by `(a₁b₂/(a₂b₁))^{it}`.
* `eq_of_mul_eq`: on coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`, so the diagonal
  `a₁b₂ = a₂b₁` of Young's (5.26) is exactly `x = y`.
* `sum_norm_sq_lam1_diag`: the diagonal part is `φ(m) ∑_{(ab, m) = 1} |α_{a,b}|²`.
-/

open Finset

namespace Young.Hybrid















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- On coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`. -/
theorem solution {x y : ℕ × ℕ} (hx : Nat.Coprime x.1 x.2) (hy : Nat.Coprime y.1 y.2)
    (h : x.1 * y.2 = y.1 * x.2) : x = y := by
  have h1 : x.1 ∣ y.1 := hx.dvd_of_dvd_mul_right ⟨y.2, by rw [h, mul_comm]⟩
  have h2 : y.1 ∣ x.1 := hy.dvd_of_dvd_mul_right ⟨x.2, by rw [← h, mul_comm]⟩
  have ha : x.1 = y.1 := Nat.dvd_antisymm h1 h2
  have h3 : x.2 ∣ y.2 := hx.symm.dvd_of_dvd_mul_left ⟨y.1, by rw [h, mul_comm]⟩
  have h4 : y.2 ∣ x.2 := hy.symm.dvd_of_dvd_mul_left ⟨x.1, by rw [← h, mul_comm]⟩
  exact Prod.ext ha (Nat.dvd_antisymm h3 h4)
