-- Prove2me | solution 1 for erdos971_earlier_primes_reduction_v3
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:36.753243+00:00
-- url     : https://prove2.me/submissions/4e672efa-c328-4726-9ccb-6730713f37f2

import Mathlib

open Filter Finset Real

theorem solution
    (hcount : ∀ d : ℕ, 0 < d → ∀ x y : ℝ, x ≤ y →
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      ∃ r : ℕ,
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, k p) ^ 2 ≤
          (r : ℝ) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (k p) ^ 2 ∧
        d.totient + r ≤
          ((Finset.range d).filter (fun a => a.Coprime d ∧ ((sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} : ℕ) : ℝ) > y)).card +
            Nat.primeCounting ⌊y⌋₊)
    (hpairs : ∃ δ > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      δ * d.totient ≤ ∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, k p)
    (hsieve : ∃ B > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      (∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, (k p) ^ 2) ≤ B * d.totient)
    (hpi : ∀ c > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (Nat.primeCounting ⌊(1 + c) * d.totient * log d⌋₊ : ℝ) ≤ (1 + 2 * c) * d.totient) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d in atTop,
      C * (d.totient : ℝ) ≤
        ((Finset.range d).filter (fun a => a.Coprime d ∧ ((sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} : ℕ) : ℝ) > (1 + c) * d.totient * log d)).card := by
  obtain ⟨δ, hδ, hpairs'⟩ := hpairs
  obtain ⟨B, hB, hsieve'⟩ := hsieve
  let c := δ ^ 2 / (3 * B)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, c, hc, ?_⟩
  filter_upwards [hpairs', hsieve', hpi c hc, eventually_ge_atTop 1] with d hp hs ht hd
  have hf : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast hd)
  have hxy : (d.totient : ℝ) * log d ≤ (1 + c) * d.totient * log d := by
    rw [add_mul, one_mul, add_mul]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨r, hsq, hcard⟩ := hcount d hd _ _ hxy
  have hr : 3 * c * d.totient ≤ (r : ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hB hf)
    calc
      _ = (δ * d.totient) ^ 2 := by unfold c; field_simp
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hp 2).trans
        (hsq.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r)))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hreal
  linarith only [hreal, hr, ht]
