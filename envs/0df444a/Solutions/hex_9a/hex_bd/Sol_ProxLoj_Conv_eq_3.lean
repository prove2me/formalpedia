-- Prove2me | solution 1 for ProxLoj.Conv.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:17.5726+00:00
-- url     : https://prove2.me/submissions/604b7846-691c-4efc-80c5-7197a68694ca

import Mathlib
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_dd.hex_b5.Def_NonsmoothLojasiewicz_Continuous_slope
import Definitions.hex_ec.hex_9b.Def_ProxLoj_Conv_Setting

open Filter Topology NonconvexSplitting.Shared NonsmoothLojasiewicz.Continuous ProxLoj.Conv
open scoped InnerProductSpace

private lemma penalty_diff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (a y z : X) (t : ℝ) :
    ‖y - a‖ ^ 2 / (2 * t) - ‖z - a‖ ^ 2 / (2 * t) =
      ⟪t⁻¹ • (a - y), z - y⟫_ℝ - ‖z - y‖ ^ 2 / (2 * t) := by
  rw [norm_sub_rev y a, norm_sub_rev z a, show a - z = a - y - (z - y) by abel,
    norm_sub_sq_real (a - y) (z - y), real_inner_smul_left]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hproper : IsProper f)
    (lam : ℕ → ℝ) (hpos : ∀ k, 0 < lam k)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (hx : IsProxRun f lam x) :
    ∀ k, ∃ g ∈ LimitingSubdiff f (x (k + 1)), x (k + 1) = x k - lam k • g := by
  intro k
  let y := x (k + 1)
  let g := (lam k)⁻¹ • (x k - y)
  have ht := hpos k
  have hy : f y ≠ ⊤ := by
    obtain ⟨u, hu⟩ := hproper.2
    have h := (hx k u).trans_lt (EReal.add_lt_top hu (EReal.coe_ne_top _))
    intro heq
    change f (x (k + 1)) = ⊤ at heq
    rw [heq, EReal.top_add_coe] at h
    exact lt_irrefl _ h
  have hreg : IsRegularSubgrad f y g := by
    refine ⟨hy, ?_⟩
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds y (show 0 < ε * (2 * lam k) by positivity)]
      with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hquad : ‖z - y‖ ^ 2 / (2 * lam k) ≤ ε * ‖z - y‖ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * lam k), sq, mul_right_comm ε]
      exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
    have h := EReal.sub_le_of_le_add (hx k z)
    rw [add_sub_assoc, ← EReal.coe_sub, penalty_diff] at h
    exact le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (sub_le_sub_left hquad _))) h
  refine ⟨g, ⟨hy, fun _ => y, fun _ => g, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, fun _ => hreg⟩, ?_⟩
  dsimp only [g, y]
  rw [smul_inv_smul₀ ht.ne', sub_sub_cancel]
