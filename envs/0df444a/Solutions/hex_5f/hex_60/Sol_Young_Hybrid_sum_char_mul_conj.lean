-- Prove2me | solution 1 for Young.Hybrid.sum_char_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:55.126027+00:00
-- url     : https://prove2.me/submissions/924a89a7-6c62-48a3-b28f-b4793e13d1de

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
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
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

theorem conj_char_eq_inv {m : ℕ} (ψ : DirichletCharacter ℂ m) {v : ZMod m} (hv : IsUnit v) :
    (starRingEnd ℂ) (ψ v) = ψ v⁻¹ := by
  have h1 : ψ v * ψ v⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hv, map_one]
  have h2 : ψ v * (starRingEnd ℂ) (ψ v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    obtain ⟨u, rfl⟩ := hv
    rw [ψ.unit_norm_eq_one u]; norm_num
  have h0 : ψ v ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)













end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **Orthogonality**: `∑_{ψ mod m} ψ(u) \bar{ψ(v)} = φ(m)` if `(v, m) = 1` and `u ≡ v (mod m)`,
and `0` otherwise. -/
theorem solution {m : ℕ} [NeZero m] (u v : ℕ) :
    ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
      if Nat.Coprime v m ∧ (u : ZMod m) = v then (m.totient : ℂ) else 0 := by
  by_cases hv : Nat.Coprime v m
  · have hu : IsUnit (v : ZMod m) := (ZMod.isUnit_iff_coprime v m).2 hv
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (u : ZMod m)
    have e : ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
        ∑ ψ : DirichletCharacter ℂ m, ψ (v : ZMod m)⁻¹ * ψ (u : ZMod m) :=
      sum_congr rfl fun ψ _ ↦ by rw [conj_char_eq_inv ψ hu, mul_comm]
    rw [e, this]
    exact if_congr ⟨fun h ↦ ⟨hv, h.symm⟩, fun h ↦ h.2.symm⟩ rfl rfl
  · have h0 : ∀ ψ : DirichletCharacter ℂ m, ψ v = 0 := fun ψ ↦ char_natCast_eq_zero ψ hv
    simp [h0, hv]
