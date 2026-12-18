-- Prove2me | solution 1 for ReputationExit.cutoff_cost_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:12:13.96823+00:00
-- url     : https://prove2.me/submissions/76915a37-0678-4cd3-b982-bcfd9338b7cf

import Theorems.hex_7d.hex_f5.Thm_ReputationExit_gain_cost_strict
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cutoff_cost_monotone_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c c' : ℝ} (hcc : c < c') {x x' : ℝ}
    (hx : G.gain ς c (RegimeGame.cutoff x).1 x = 0)
    (hx'1 : ∀ y < x', 0 < G.gain ς c' (RegimeGame.cutoff y).1 y)
    (hx'2 : ∀ y, x' < y → G.gain ς c' (RegimeGame.cutoff y).1 y < 0) :
    x' < x ∧ ∀ θh : ℝ → ℝ,
      (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) → θh x' < θh x := by
  obtain ⟨θ0, hθ0m, hθ0⟩ := cutoff_threshold G hς hA3.2.2.1 hA3.2.2.2.2.2.2.1 hA3.2.2.2.2.2.2.2.1
  have hcont := (cutoff_gain_continuous G hς hA3 θ0 hθ0).2.2.2 c'
  set Φ : ℝ → ℝ := fun y => G.gain ς c' (RegimeGame.cutoff y).1 y with hΦ
  -- Φ vanishes at x'
  have hge : 0 ≤ Φ x' := by
    have hcl : IsClosed {y | 0 ≤ Φ y} := isClosed_le continuous_const hcont
    have hsub : Iio x' ⊆ {y | 0 ≤ Φ y} := fun y hy => (hx'1 y hy).le
    have := hcl.closure_subset_iff.2 hsub
    exact this (by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl)
  have hle : Φ x' ≤ 0 := by
    have hcl : IsClosed {y | Φ y ≤ 0} := isClosed_le hcont continuous_const
    have hsub : Ioi x' ⊆ {y | Φ y ≤ 0} := fun y hy => (hx'2 y hy).le
    have := hcl.closure_subset_iff.2 hsub
    exact this (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)
  have hz : Φ x' = 0 := le_antisymm hle hge
  -- Φ(c', x) < Φ(c, x) = 0
  have hlt : Φ x < 0 := by
    have := gain_cost_strict G hς hA3 x x hcc
    simp only [hΦ]; linarith
  have hxx : x' < x := by
    rcases lt_trichotomy x' x with h | h | h
    · exact h
    · rw [h] at hz; linarith
    · linarith [hx'1 x h]
  refine ⟨hxx, fun θh hθh => ?_⟩
  have heq : ∀ k, θh k = θ0 k := fun k =>
    le_antisymm (((hθ0 k (θh k)).1 ((hθh k (θh k)).2 le_rfl)))
      (((hθh k (θ0 k)).1 ((hθ0 k (θ0 k)).2 le_rfl)))
  rw [heq, heq]; exact hθ0m hxx

end ReputationExit

open ReputationExit in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c c' : ℝ} (hcc : c < c') {x x' : ℝ}
    (hx : G.gain ς c (RegimeGame.cutoff x).1 x = 0)
    (hx'1 : ∀ y < x', 0 < G.gain ς c' (RegimeGame.cutoff y).1 y)
    (hx'2 : ∀ y, x' < y → G.gain ς c' (RegimeGame.cutoff y).1 y < 0) :
    x' < x ∧ ∀ θh : ℝ → ℝ,
      (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) → θh x' < θh x :=
  ReputationExit.cutoff_cost_monotone_main G hς hA3 hcc hx hx'1 hx'2
