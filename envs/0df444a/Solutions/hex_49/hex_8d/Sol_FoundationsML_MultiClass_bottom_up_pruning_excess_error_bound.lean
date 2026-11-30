-- Prove2me | solution 1 for FoundationsML.MultiClass.bottom_up_pruning_excess_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:27.918144+00:00
-- url     : https://prove2.me/submissions/dff74f54-cb85-45d9-aed3-fd1487f9297b

import Mathlib
import Theorems.hex_79.hex_62.Thm_FoundationsML_MultiClass_bottom_up_pruning_excess_error_sum_bound

open Finset

theorem solution {ι : Type*} (V : Finset ι) (m n δ t sopt lopt : ℝ) (hm : 0 < m) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδm : δ ≤ m) (hδt : δ ≤ t) (hts : t ≤ sopt) (hlo : 0 ≤ lopt)
    (hV : (V.card : ℝ) ≤ t)
    (p mv l sz : ι → ℝ)
    (hp : ∀ v ∈ V, 0 ≤ p v) (hmv : ∀ v ∈ V, 0 < mv v) (hl : ∀ v ∈ V, 0 ≤ l v)
    (hlopt : ∀ v ∈ V, l v ≤ lopt) (hsz : ∀ v ∈ V, 1 ≤ sz v) (hszsum : ∑ v ∈ V, sz v ≤ sopt)
    (hmsum : ∑ v ∈ V.filter (fun v => 12 * Real.log (t / δ) / m < p v), mv v ≤ m * lopt)
    (c : ℝ) (hc : 0 ≤ c) (e0 e0h eT eTh : ι → ℝ) :
    let r : ι → ℝ := fun v => (l v + sz v) * Real.log n + Real.log (m / δ)
    (∀ v ∈ V, r v ≤ mv v) →
    (∀ v ∈ V, 12 * Real.log (t / δ) / m < p v → p v < 2 * mv v / m) →
    -- Lemma 1 for the best leaf at `v` (path complexity `(ℓ_v + 1) log n`)
    (∀ v ∈ V, e0 v - e0h v ≤ Real.sqrt (((l v + 1) * Real.log n + Real.log (m / δ)) / mv v)) →
    -- Lemma 1 for the subtree `T*_v`
    (∀ v ∈ V, eTh v - eT v ≤ Real.sqrt (r v / mv v)) →
    -- pruning rule (1) with penalty `α = c √(r_v / m_v)`
    (∀ v ∈ V, e0h v ≤ eTh v + c * Real.sqrt (r v / mv v)) →
    ∑ v ∈ V, (e0 v - eT v) * p v ≤
      (2 + c) * (12 * Real.log (sopt / δ) * sopt / m +
        2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt))) := by
  intro r hrm hL4 hd0 hdT hpr
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have key := FoundationsML.MultiClass.bottom_up_pruning_excess_error_sum_bound V m n δ t sopt lopt
    hm hn hδ hδm hδt hts hlo hV p mv l sz hp hmv hl hlopt (fun v hv => by linarith [hsz v hv])
    hszsum hmsum hrm hL4
  have hterm : ∀ v ∈ V, (e0 v - eT v) * p v ≤ (2 + c) * (Real.sqrt (r v / mv v) * p v) := by
    intro v hv
    have h1 : Real.sqrt (((l v + 1) * Real.log n + Real.log (m / δ)) / mv v) ≤
        Real.sqrt (r v / mv v) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (hmv v hv).le
      simp only [r]
      have := hsz v hv
      nlinarith
    have h2 : e0 v - eT v ≤ (2 + c) * Real.sqrt (r v / mv v) := by
      have := hd0 v hv; have := hdT v hv; have := hpr v hv
      linarith
    calc (e0 v - eT v) * p v ≤ ((2 + c) * Real.sqrt (r v / mv v)) * p v :=
          mul_le_mul_of_nonneg_right h2 (hp v hv)
      _ = (2 + c) * (Real.sqrt (r v / mv v) * p v) := by ring
  calc ∑ v ∈ V, (e0 v - eT v) * p v ≤ ∑ v ∈ V, (2 + c) * (Real.sqrt (r v / mv v) * p v) :=
        sum_le_sum hterm
    _ = (2 + c) * ∑ v ∈ V, Real.sqrt (r v / mv v) * p v := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by linarith)
