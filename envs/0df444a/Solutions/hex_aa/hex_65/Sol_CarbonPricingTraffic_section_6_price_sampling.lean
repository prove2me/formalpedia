-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_price_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:58:33.212188+00:00
-- url     : https://prove2.me/submissions/fcb75223-8085-4bcf-8226-462c9ad7c9c0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (lam : ℕ → ℝ) (hlam0 : 0 ≤ lam 0) (hmono : StrictMono lam) (xs : ℕ → N.Flow)
    (hxs : ∀ k, xs k ∈ N.WE1 τ g0 (lam k)) :
    (∀ k (t : ℝ), lam k < t → t < lam (k + 1) → ∀ x ∈ N.WE1 τ g0 t,
      N.G1 g0 (xs (k + 1)) ≤ N.G1 g0 x ∧ N.G1 g0 x ≤ N.G1 g0 (xs k)) ∧
    ∀ (n : ℕ) (η : ℝ), 0 < η →
      η * ((Finset.range n).filter
        (fun k => η < N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1)))).card ≤
        N.G1 g0 (xs 0) - N.G1 g0 (xs n) := by
  have hpos : ∀ k, 0 ≤ lam k := fun k => le_trans hlam0 (hmono.monotone (Nat.zero_le k))
  refine ⟨fun k t h1 h2 x hx => ⟨?_, ?_⟩, fun n η hη => ?_⟩
  · exact (lemma_4_1 N τ Φ hΦ g0 hg0 t (lam (k + 1)) (le_trans (hpos k) h1.le) h2 x (xs (k + 1))
      hx (hxs (k + 1))).1
  · exact (lemma_4_1 N τ Φ hΦ g0 hg0 (lam k) t (hpos k) h1 (xs k) x (hxs k) hx).1
  · have step : ∀ k, 0 ≤ N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1)) := fun k => by
      have := (lemma_4_1 N τ Φ hΦ g0 hg0 (lam k) (lam (k + 1)) (hpos k)
        (hmono (Nat.lt_succ_self k)) (xs k) (xs (k + 1)) (hxs k) (hxs (k + 1))).1
      linarith
    rw [← Finset.sum_range_sub' (fun k => N.G1 g0 (xs k)) n]
    calc η * ((Finset.range n).filter
          (fun k => η < N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1)))).card
        = ∑ k ∈ (Finset.range n).filter
            (fun k => η < N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1))), η := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ (Finset.range n).filter
            (fun k => η < N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1))),
            (N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1))) :=
          Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2.le
      _ ≤ ∑ k ∈ Finset.range n, (N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => step k)
