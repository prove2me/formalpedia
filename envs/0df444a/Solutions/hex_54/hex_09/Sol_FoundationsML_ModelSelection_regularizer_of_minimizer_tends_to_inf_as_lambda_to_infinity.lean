-- Prove2me | solution 1 for FoundationsML.ModelSelection.regularizer_of_minimizer_tends_to_inf_as_lambda_to_infinity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:58.444819+00:00
-- url     : https://prove2.me/submissions/6e251770-b90e-421d-acb4-494e0c6a237c

import Mathlib

open Filter Topology

theorem solution {α : Type} [Nonempty α] (F R : α → ℝ) (hF : BddBelow (Set.range F))
    (hR : BddBelow (Set.range R)) (hl : ℝ → α)
    (hmin : ∀ lam : ℝ, 0 < lam → ∀ g, F (hl lam) + lam * R (hl lam) ≤ F g + lam * R g) :
    Tendsto (fun lam : ℝ => R (hl lam)) atTop (𝓝 (⨅ h, R h)) := by
  set M := ⨅ h, R h with hM
  obtain ⟨L, hL⟩ := hF
  have hFL : ∀ h, L ≤ F h := fun h => hL ⟨h, rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun lam => lt_of_lt_of_le ha (ciInf_le hR _),
    fun b hb => ?_⟩
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt hb
  -- R (hl lam) ≤ R g + (F g - L) / lam
  have hc : Tendsto (fun lam : ℝ => R g + (F g - L) * lam⁻¹) atTop (𝓝 (R g)) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (F g - L)
    simpa using this.const_add (R g)
  filter_upwards [hc.eventually (gt_mem_nhds hg), eventually_gt_atTop (0 : ℝ)] with lam hlt hpos
  refine lt_of_le_of_lt ?_ hlt
  have h1 := hmin lam hpos g
  have h2 := hFL (hl lam)
  have : lam * R (hl lam) ≤ lam * R g + (F g - L) := by linarith
  have h3 : lam * R (hl lam) ≤ lam * (R g + (F g - L) * lam⁻¹) := by
    rw [mul_add, mul_comm (F g - L), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact this
  exact le_of_mul_le_mul_left h3 hpos
