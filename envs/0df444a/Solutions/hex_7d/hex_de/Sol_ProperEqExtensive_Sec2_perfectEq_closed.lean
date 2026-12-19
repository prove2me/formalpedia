-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:29:43.541241+00:00
-- url     : https://prove2.me/submissions/551d2031-3539-47f2-b672-d778f94d9381

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_closed' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsPerfectEq (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsPerfectEq πs := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hstep : ∀ k : ℕ, ∃ (ε : ℝ) (y : ∀ j, S j → ℝ), 0 < ε ∧ ε < 1 / ((k : ℝ) + 1) ∧
      dist y (πk k) < 1 / ((k : ℝ) + 1) ∧ G.IsEpsPerfectEq ε y := by
    intro k
    obtain ⟨πt, εt, hp, hε, hl, hπ⟩ := hk k
    have e1 : ∀ᶠ t in atTop, dist (πt t) (πk k) < 1 / ((k : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.1 hl).eventually (gt_mem_nhds (hpos k))
    have e2 : ∀ᶠ t in atTop, εt t < 1 / ((k : ℝ) + 1) := hε.eventually (gt_mem_nhds (hpos k))
    obtain ⟨t, h1, h2⟩ := (e1.and e2).exists
    exact ⟨εt t, πt t, hp t, h2, h1, hπ t⟩
  choose ε y hε0 hε1 hd hy using hstep
  refine ⟨y, ε, hε0, ?_, ?_, hy⟩
  · exact squeeze_zero (fun k => (hε0 k).le) (fun k => (hε1 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_iff_dist_tendsto_zero]
    have h2 := tendsto_iff_dist_tendsto_zero.1 hlim
    have hsum : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + dist (πk k) πs) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add h2
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
    have := dist_triangle (y k) (πk k) πs
    linarith [hd k]

end ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsPerfectEq (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsPerfectEq πs :=
  ProperEqExtensive.Sec2.perfectEq_closed' G πk πs hk hlim
