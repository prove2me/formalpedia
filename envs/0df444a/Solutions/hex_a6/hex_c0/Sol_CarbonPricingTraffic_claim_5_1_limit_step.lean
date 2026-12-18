-- Prove2me | solution 1 for CarbonPricingTraffic.claim_5_1_limit_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:56:25.601831+00:00
-- url     : https://prove2.me/submissions/b0f940ae-0c84-41f2-b6ae-1dea96575ab1

import Mathlib

theorem solution {P : Type} [Fintype P] (F : Set (P → ℝ)) (hF : IsCompact F)
    (Φ : ℝ → (P → ℝ) → ℝ) (hΦ : Continuous fun q : ℝ × (P → ℝ) => Φ q.1 q.2)
    (G : (P → ℝ) → ℝ) (hG : Continuous G) (S : Set ℝ) (hS : IsClosed S)
    (lam : ℕ → ℝ) (ls : ℝ) (x : ℕ → P → ℝ) (hl : Filter.Tendsto lam Filter.atTop (nhds ls))
    (hxF : ∀ n, x n ∈ F) (hmin : ∀ n, ∀ y ∈ F, Φ (lam n) (x n) ≤ Φ (lam n) y)
    (hGS : ∀ n, G (x n) ∈ S) :
    ∃ xs ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xs) ∧
      (∀ y ∈ F, Φ ls xs ≤ Φ ls y) ∧ G xs ∈ S := by
  obtain ⟨xs, hxsF, φ, hφ, hlim⟩ := hF.tendsto_subseq hxF
  have hlφ : Filter.Tendsto (lam ∘ φ) Filter.atTop (nhds ls) := hl.comp hφ.tendsto_atTop
  refine ⟨xs, hxsF, φ, hφ, hlim, fun y hy => ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => Φ (lam (φ n)) (x (φ n))) Filter.atTop (nhds (Φ ls xs)) := by
      have := (hΦ.tendsto (ls, xs)).comp (hlφ.prodMk_nhds hlim)
      simpa [Function.comp_def] using this
    have h2 : Filter.Tendsto (fun n => Φ (lam (φ n)) y) Filter.atTop (nhds (Φ ls y)) := by
      have := (hΦ.tendsto (ls, y)).comp (hlφ.prodMk_nhds tendsto_const_nhds)
      simpa [Function.comp_def] using this
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hmin (φ n) y hy
  · have := (hG.tendsto xs).comp hlim
    exact hS.mem_of_tendsto this (Filter.Eventually.of_forall fun n => hGS (φ n))
