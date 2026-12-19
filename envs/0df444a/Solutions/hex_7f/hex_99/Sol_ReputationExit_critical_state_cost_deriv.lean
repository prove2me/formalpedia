-- Prove2me | solution 1 for ReputationExit.critical_state_cost_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:54:49.88562+00:00
-- url     : https://prove2.me/submissions/92072540-911b-4fc6-8314-e436bb1692b7

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_fb.hex_10.Thm_ReputationExit_critical_state_deriv

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- **Derivative of the critical state in the cost** (proof of Proposition 5, p. 35): if the
equilibrium cutoff `x*(c)` is differentiable in `c` with derivative `d`, then
`θ*(c) = θ̂(x*(c))` is differentiable with derivative
`-(f_x(x*|θ*) d) / (∂₂F_x(x*|θ*) - 1)`, where `f_x(x|θ) = q((x-θ)/ς)/ς` and
`∂₂F_x(x|θ) = -q((x-θ)/ς)/ς`; this derivative is negative when `x*` is decreasing. -/
theorem critical_state_cost_deriv_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hqc : Continuous G.q) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (xs : ℝ → ℝ) (c d : ℝ) (hxs : HasDerivAt xs d c) :
    HasDerivAt (fun c' => θh (xs c'))
      (-((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1)) c ∧
    (d < 0 → -((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1) < 0) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = G.q ((xs c - θh (xs c)) / ς) := ⟨_, rfl⟩
  rw [← hQ]
  have hQp : 0 < Q := hQ ▸ hqpos _
  have hd := (critical_state_deriv G hς hqc hqpos hqi hq1 θh hθh (xs c)).2
  rw [← hQ] at hd
  have heq : -((Q / ς) * d) / (-(Q / ς) - 1) = Q / (Q + ς) * d := by
    have h1 : -(Q / ς) - 1 = -((Q + ς) / ς) := by field_simp; ring
    rw [h1]
    field_simp
  rw [heq]
  refine ⟨hd.comp c hxs, fun hd0 => ?_⟩
  exact mul_neg_of_pos_of_neg (div_pos hQp (by linarith)) hd0

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hqc : Continuous G.q) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (xs : ℝ → ℝ) (c d : ℝ) (hxs : HasDerivAt xs d c) :
    HasDerivAt (fun c' => θh (xs c'))
      (-((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1)) c ∧
    (d < 0 → -((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1) < 0) :=
  ReputationExit.critical_state_cost_deriv_main G hς hqc hqpos hqi hq1 θh hθh xs c d hxs
