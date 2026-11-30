-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.collision_label_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:14.143501+00:00
-- url     : https://prove2.me/submissions/7603ac26-0ab5-4c3c-b8b1-5978b94b9fe3

import Mathlib

set_option autoImplicit false

theorem solution (N p k : ℕ) (hN : 0 < N) (f : Fin N → Fin N)
    (hk : ∀ r : Fin N, p ≤ r.val → (Finset.univ.filter (fun x => f x = r)).card ≤ k) :
    (∑ r : Fin N, ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
      (k : ℝ) / N + (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < p),
        ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
  set c : Fin N → ℕ := fun r => (Finset.univ.filter (fun x => f x = r)).card with hc
  have htot : ∑ r : Fin N, c r = N := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := Finset.univ) (f := f) (fun x _ => Finset.mem_univ _)
    simpa [hc] using this.symm
  have hnat : ∑ r : Fin N, c r ^ 2 ≤
      k * N + ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < p), c r ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < p)]
    have hbig : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < p), c r ^ 2 ≤ k * N := by
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < p), c r ^ 2
          ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < p), k * c r := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have := hk r (by simp at hr; omega)
            rw [sq]; exact Nat.mul_le_mul_right _ this
        _ ≤ ∑ r : Fin N, k * c r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
        _ = k * N := by rw [← Finset.mul_sum, htot]
    omega
  have hreal : (∑ r : Fin N, (c r : ℝ) ^ 2) ≤
      (k : ℝ) * N + ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < p), (c r : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (k : ℝ) / N = (k : ℝ) * N / (N : ℝ) ^ 2 := by
    field_simp
  rw [e1, ← add_div]
  exact div_le_div_of_nonneg_right hreal (by positivity)
