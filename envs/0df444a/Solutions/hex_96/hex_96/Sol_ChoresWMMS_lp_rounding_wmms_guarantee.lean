-- Prove2me | solution 1 for ChoresWMMS.lp_rounding_wmms_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:11:35.867484+00:00
-- url     : https://prove2.me/submissions/78d585d9-544a-45d5-b917-7763f8fdef2c

import Theorems.hex_75.hex_0e.Thm_ChoresWMMS_additive_assignment_rounding

open Finset

theorem solution {m n : ℕ} (v : Fin m → Fin n → ℝ) (w μ : Fin m → ℝ)
    (hv : ∀ i h, 0 ≤ v i h) (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 < μ i) (ρ β : ℝ) (hρ : 0 ≤ ρ)
    (x : Fin m → Fin n → ℝ) (hx0 : ∀ i h, 0 ≤ x i h) (hx1 : ∀ h, ∑ i, x i h = 1)
    (hload : ∀ i, ∑ h, (w i * v i h / μ i) * x i h ≤ β * w i)
    (helig : ∀ i h, 0 < x i h → w i * v i h / μ i ≤ ρ * w i) :
    ∃ σ : Fin n → Fin m, (∀ h, 0 < x (σ h) h) ∧
      ∀ i, ∑ h ∈ Finset.univ.filter (fun h => σ h = i), v i h ≤ (β + ρ) * μ i := by
  obtain ⟨σ, hσ, hcost⟩ := ChoresWMMS.additive_assignment_rounding
    (fun i h => w i * v i h / μ i) (fun i => β * w i) (fun i => ρ * w i)
    (fun i h => div_nonneg (mul_nonneg (hw i).le (hv i h)) (hμ i).le) x hx0 hx1 hload
    (fun i => mul_nonneg hρ (hw i).le) helig
  refine ⟨σ, hσ, fun i => ?_⟩
  have h1 := hcost i
  have hs : ∑ h ∈ Finset.univ.filter (fun h => σ h = i), w i * v i h / μ i
      = (w i / μ i) * ∑ h ∈ Finset.univ.filter (fun h => σ h = i), v i h := by
    rw [mul_sum]; refine sum_congr rfl (fun h _ => ?_); ring
  rw [hs] at h1
  have hwμ : 0 < w i / μ i := div_pos (hw i) (hμ i)
  have h2 : ∑ h ∈ Finset.univ.filter (fun h => σ h = i), v i h ≤ (β * w i + ρ * w i) / (w i / μ i) := by
    rw [le_div_iff₀ hwμ]; linarith
  have h3 : (β * w i + ρ * w i) / (w i / μ i) = (β + ρ) * μ i := by
    field_simp [(hw i).ne', (hμ i).ne']
  linarith
