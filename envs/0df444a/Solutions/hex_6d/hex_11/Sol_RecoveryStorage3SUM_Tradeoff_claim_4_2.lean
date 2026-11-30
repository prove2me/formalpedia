-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:35.891844+00:00
-- url     : https://prove2.me/submissions/a4e7ce25-3cfd-45cb-ab58-be40930c4ea0

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) (hp : 0 < p) (f : Fin (2 * p) → Fin (2 * p))
    (hf : ∀ x, p ≤ (f x).val → (f x).val = p + x.val % p) :
    (∑ r : Fin (2 * p), ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (2 * p) ^ 2 ≤
      1 / p + (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p),
        ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (4 * p ^ 2) := by
  set c : Fin (2 * p) → ℕ := fun r => (Finset.univ.filter (fun x => f x = r)).card with hc
  -- each label r ≥ p has at most two preimages
  have hle2 : ∀ r : Fin (2 * p), ¬ r.val < p → c r ≤ 2 := by
    intro r hr
    have hinj : Set.InjOn (fun x : Fin (2 * p) => x.val / p)
        (Finset.univ.filter (fun x => f x = r) : Set (Fin (2 * p))) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      have h1 := hf x (by rw [hx]; omega)
      have h2 := hf y (by rw [hy]; omega)
      rw [hx] at h1; rw [hy] at h2
      have hm : x.val % p = y.val % p := by omega
      simp only at hxy
      apply Fin.ext
      rw [← Nat.div_add_mod x.val p, ← Nat.div_add_mod y.val p, hxy, hm]
    have := Finset.card_le_card_of_injOn (fun x : Fin (2 * p) => x.val / p)
      (t := Finset.range 2) (by
        intro x _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := x.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)) hinj
    simpa [hc] using this
  have htot : ∑ r : Fin (2 * p), c r = 2 * p := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * p))))
      (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [hc] using this.symm
  have hnat : ∑ r : Fin (2 * p), c r ^ 2 ≤
      4 * p + ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p), c r ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * p) => r.val < p)]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.val < p), c r ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.val < p), 2 * c r := by
      apply Finset.sum_le_sum
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have := hle2 r hr
      nlinarith
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.val < p), 2 * c r ≤
        ∑ r : Fin (2 * p), 2 * c r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have h3 : ∑ r : Fin (2 * p), 2 * c r = 4 * p := by rw [← Finset.mul_sum, htot]; ring
    rw [h3] at h2
    omega
  have hreal : ∑ r : Fin (2 * p), (c r : ℝ) ^ 2 ≤
      4 * p + ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p), (c r : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  show (∑ r : Fin (2 * p), (c r : ℝ) ^ 2) / (2 * p) ^ 2 ≤
    1 / p + (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p), (c r : ℝ) ^ 2) / (4 * p ^ 2)
  rw [show ((2:ℝ) * p) ^ 2 = 4 * p ^ 2 by ring, div_le_iff₀ (by positivity), add_mul,
    div_mul_cancel₀ _ (by positivity), show 1 / (p:ℝ) * (4 * p ^ 2) = 4 * p by field_simp]
  linarith
