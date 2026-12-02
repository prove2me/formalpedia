-- Prove2me | solution 1 for GMCPBandit.Regret.whole_sample_oracle_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:20:03.904933+00:00
-- url     : https://prove2.me/submissions/fea11a2a-cf30-411b-ba14-3bd4546e0131

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_27.hex_49.Thm_GMCPBandit_Regret_whole_curvature_transfer
import Theorems.hex_32.hex_6a.Thm_GMCPBandit_Regret_estOn_oracle_error

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma wd_abs_dot_le {d : ℕ} (x v : Fin d → ℝ) (xmax : ℝ) (hx : ∀ j, |x j| ≤ xmax) :
    |x ⬝ᵥ v| ≤ xmax * l1 v := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

private lemma wd_d2_nonneg (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    0 ≤ iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  have hcd := (hF r hr).1
  have hcv := (hF r hr).2
  have hmono := hcv.monotoneOn_deriv (fun x _ => (hcd.differentiable (by simp)) x)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (monotoneOn_univ.mp hmono).deriv_nonneg

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (xmax σ2 : ℝ) (hxmax : 0 ≤ xmax)
    (hσ2 : ∀ r ∈ Set.Icc (-Rmax) Rmax, ∀ η : ℝ, |η| ≤ b * xmax →
      iteratedDeriv 2 (fun η => negLogDens g r η) η ≤ σ2)
    (A W Bad : Finset ℕ) (hWA : W ⊆ A) (hWne : W.Nonempty)
    (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (hx : ∀ s ∈ A, ∀ i, |x s i| ≤ xmax)
    (hy : ∀ s ∈ A, y s ∈ Set.Icc (-Rmax) Rmax) (U : Set (Fin d → ℝ))
    (hBad : ∀ s ∈ A, x s ∈ U → s ∉ W → s ∈ Bad) (ε : ℝ) (hBadc : (Bad.card : ℝ) ≤ ε * A.card)
    (S : Finset (Fin d)) (βs : Fin d → ℝ) (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0)
    (κ1 : ℝ)
    (hall : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ1 * l1 (restrictTo S u) ^ 2 * A.card ≤
        ∑ s ∈ A, U.indicator (fun _ => (1 : ℝ)) (x s) *
          iteratedDeriv 2 (fun η => negLogDens g (y s) η) (x s ⬝ᵥ ξ) * (x s ⬝ᵥ u) ^ 2)
    (c : ℝ) (hc : 2 * c = κ1 - 16 * σ2 * xmax ^ 2 * ε) (hc0 : 0 < c)
    (lam a : ℝ) (hlam : 0 < lam) (hca : 15 ≤ c * a) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ i, |(∑ s ∈ W, deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i) / W.card| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|) :
    l1 (estOn sel lam a W x y - βs) ≤ 4 * γ / c := by
  have hε : 16 * σ2 * xmax ^ 2 * ε ≤ κ1 := by linarith
  refine estOn_oracle_error g Rmax b sel hsel hF W hWne x y (fun s hs => hy s (hWA hs)) S βs hβs
    hsupp lam a c hlam hc0 hca γ hγ0 hγ hγlam hβmin ?_
  intro ξ hξ u hu
  have h := whole_curvature_transfer A W Bad hWA hWne x U
    (fun s => iteratedDeriv 2 (fun η => negLogDens g (y s) η) (x s ⬝ᵥ ξ)) σ2 xmax hxmax
    (fun s hs => wd_d2_nonneg g Rmax hF (y s) (hy s hs) _)
    (fun s hs => hσ2 (y s) (hy s hs) _ (by
      have := wd_abs_dot_le (x s) ξ xmax (hx s hs)
      nlinarith [hxmax]))
    hx hBad S κ1 ε hBadc u hu
    (by
      have := hall ξ hξ u hu
      refine this.trans (le_of_eq (Finset.sum_congr rfl fun s _ => by ring)))
    hε
  rw [← hc] at h
  exact h

