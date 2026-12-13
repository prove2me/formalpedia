-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveInverseConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:06.646743+00:00
-- url     : https://prove2.me/submissions/4ff613a4-b0dd-4b43-b05e-89deb013b541

import Mathlib
open Filter Set
open scoped Topology
noncomputable section

theorem solution (ψ : ℝ → ℝ) (ψn : ℕ → ℝ → ℝ)
    (r : ℝ → ℝ) (rn : ℕ → ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 < q → 0 ≤ r q ∧ ψ (r q) = q)
    (hCut : ∀ q θ : ℝ, 0 < q → 0 ≤ θ → (q < ψ θ ↔ r q < θ))
    (hCutn : ∀ n q θ, 0 < q → 0 ≤ θ → (q < ψn n θ ↔ rn n q < θ))
    (hConv : ∀ q : ℝ, 0 < q → Tendsto (fun n => rn n q) atTop (𝓝 (r q)))
    (θ : ℝ) (hθ : 0 ≤ θ) (hψ : 0 < ψ θ) :
    Tendsto (fun n => ψn n θ) atTop (𝓝 (ψ θ)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let e := min (ψ θ/2) (η/2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heq : e ≤ ψ θ/2 := min_le_left _ _
  have heη : e ≤ η/2 := min_le_right _ _
  let ql := ψ θ-e
  let qh := ψ θ+e
  have hql : 0 < ql := by dsimp [ql]; linarith
  have hqh : 0 < qh := by dsimp [qh]; linarith
  have hrl : r ql < θ := (hCut ql θ hql hθ).1 (by dsimp [ql]; linarith)
  have hru : θ < r qh := by
    let qm := ψ θ+e/2
    have hqm : 0 < qm := by dsimp [qm]; linarith
    have hθm : θ ≤ r qm := le_of_not_gt (fun H =>
      (by dsimp [qm]; linarith : ¬ qm < ψ θ) ((hCut qm θ hqm hθ).2 H))
    have hmr : r qm < r qh := (hCut qm (r qh) hqm (hR qh hqh).1).1 (by rw [(hR qh hqh).2]; dsimp [qm,qh]; linarith)
    exact hθm.trans_lt hmr
  filter_upwards [(tendsto_order.mp (hConv ql hql)).2 θ hrl,
    (tendsto_order.mp (hConv qh hqh)).1 θ hru] with n hnL hnU
  have h1 : ql < ψn n θ := (hCutn n ql θ hql hθ).2 hnL
  have h2 : ψn n θ ≤ qh := le_of_not_gt (fun H => hnU.not_ge ((hCutn n qh θ hqh hθ).1 H).le)
  dsimp [ql,qh] at h1 h2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
