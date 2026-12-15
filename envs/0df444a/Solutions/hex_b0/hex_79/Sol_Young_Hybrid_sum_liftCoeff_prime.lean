-- Prove2me | solution 1 for Young.Hybrid.sum_liftCoeff_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:19.353698+00:00
-- url     : https://prove2.me/submissions/8b2b6c21-9b33-4d35-80e3-b239526b04fe

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/









theorem mem_pairs_mul {N : ℝ} {p : ℕ} (hp : p.Prime) {x : ℕ × ℕ} (hx : x ∈ pairs N)
    (hpx : ¬ p ∣ x.1 * x.2) : (p * x.1, x.2) ∈ pairs (N * p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold pairs at hx ⊢
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx ⊢
  obtain ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hcop, hlo, hhi⟩ := hx
  have hpb : ¬ p ∣ x.2 := fun h ↦ hpx (Dvd.dvd.mul_left h _)
  push_cast at hlo hhi ⊢
  have hab : (1 : ℝ) ≤ x.1 * x.2 := by
    have : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha1
    have : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb1
    nlinarith
  refine ⟨⟨⟨by nlinarith [hp.one_lt], Nat.le_floor ?_⟩, ⟨hb1, Nat.le_floor ?_⟩⟩, ?_, ?_, ?_⟩
  · push_cast
    have : (x.1 : ℝ) ≤ x.1 * x.2 := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hb1)
    nlinarith
  · have : (x.2 : ℝ) ≤ x.1 * x.2 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha1)
    nlinarith
  · exact Nat.coprime_mul_iff_left.2 ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hpb, hcop⟩
  · nlinarith
  · nlinarith







/-! ### The argument -/



variable {Θ : ThetaSel}





















end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution {β : Type*} [AddCommMonoid β] {N : ℝ} {p : ℕ} (hp : p.Prime)
    (γ : ℕ × ℕ → ℂ) (F : ℂ → ℕ × ℕ → β) (hF : ∀ y, F 0 y = 0) :
    ∑ y ∈ pairs (N * p), F (liftCoeff N p γ y) y =
      ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), F (γ x) (p * x.1, x.2) := by
  classical
  have hp0 : 0 < p := hp.pos
  set φ : ℕ × ℕ → ℕ × ℕ := fun x ↦ (p * x.1, x.2) with hφ
  have hinj : Set.InjOn φ ((pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2) : Set (ℕ × ℕ)) := by
    intro x _ y _ h
    simp only [hφ, Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp0 h.1) h.2
  have hval : ∀ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), liftCoeff N p γ (φ x) = γ x := by
    intro x hx
    rw [mem_filter] at hx
    simp only [liftCoeff, hφ, Nat.mul_div_cancel_left _ hp0]
    rw [if_pos (show _ from ⟨dvd_mul_right p _, hx.1, hx.2⟩)]
  rw [← sum_subset (s₁ := ((pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2)).image φ)
    (s₂ := pairs (N * p)) (f := fun y ↦ F (liftCoeff N p γ y) y), sum_image hinj]
  · exact sum_congr rfl fun x hx ↦ by rw [hval x hx]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx
    exact mem_pairs_mul hp hx.1 hx.2
  · intro y _ hy
    simp only [liftCoeff]
    split_ifs with h
    · exfalso
      apply hy
      refine mem_image.2 ⟨(y.1 / p, y.2), mem_filter.2 ⟨h.2.1, h.2.2⟩, ?_⟩
      simp only [hφ]
      exact Prod.ext (Nat.mul_div_cancel' h.1) rfl
    · exact hF y
