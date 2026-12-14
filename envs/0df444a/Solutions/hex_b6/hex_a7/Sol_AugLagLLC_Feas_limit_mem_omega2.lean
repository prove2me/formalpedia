-- Prove2me | solution 1 for AugLagLLC.Feas.limit_mem_omega2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:38.375703+00:00
-- url     : https://prove2.me/submissions/a7422a01-215a-4864-842e-5493b5a17387

import Mathlib
import Definitions.hex_c8.hex_45.Def_AugLagLLC_Feas_Setting

open Filter AugLagLLC.Feas
open scoped Topology

theorem solution {n m1 p1 m2 p2 : ℕ} (P : Problem n m1 p1 m2 p2) (hP : P.IsC1)
    {τ γ ρ1 : ℝ} {lamMin lamMax : Fin m1 → ℝ} {muMax : Fin p1 → ℝ} {ε : ℕ → ℝ}
    (hpar : ValidParams τ γ ρ1 lamMin lamMax muMax ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ρ : ℕ → ℝ} {lamBar : ℕ → Fin m1 → ℝ}
    {muBar : ℕ → Fin p1 → ℝ} {v : ℕ → Fin m2 → ℝ} {u : ℕ → Fin p2 → ℝ}
    (hrun : IsRun P τ γ ρ1 lamMin lamMax muMax ε x ρ lamBar muBar v u)
    {xs : EuclideanSpace ℝ (Fin n)} (hxs : MapClusterPt xs atTop x) :
    xs ∈ P.Omega2 := by
  obtain ⟨φ, hφ, hx⟩ := hxs.tendsto_subseq
  have hε : Tendsto ε atTop (𝓝 0) := hpar.2.2.2.2.2.2.2
  have hεφ := hε.comp hφ.tendsto_atTop
  have hb : ∀ᶠ j in atTop, ‖h2vec P (x (φ j))‖ ≤ ε (φ j) ∧
      ∀ i, P.g2 i (x (φ j)) ≤ ε (φ j) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with j hj
    obtain ⟨_, _, _, _, _, _, he2, _, he3, _, hg, _, hh⟩ := (hrun.2.2.2 _ hj).1
    exact ⟨hh.trans he3, fun i => (hg i).2.trans he2⟩
  obtain ⟨_, _, _, hcH, hcG⟩ := hP
  constructor
  · intro i
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto (((hcH i).continuous.tendsto xs).comp hx).norm hεφ ?_
    exact hb.mono fun j hj => (norm_le_pi_norm (h2vec P (x (φ j))) i).trans hj.1
  · intro i
    refine le_of_tendsto_of_tendsto (((hcG i).continuous.tendsto xs).comp hx) hεφ ?_
    exact hb.mono fun _ hj => hj.2 i
