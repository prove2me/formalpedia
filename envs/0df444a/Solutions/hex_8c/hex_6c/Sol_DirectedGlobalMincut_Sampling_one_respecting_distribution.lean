-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respecting_distribution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:16:35.343598+00:00
-- url     : https://prove2.me/submissions/f114257f-8df4-4c3a-bb13-2416201a8724

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_5a.hex_89.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point
import Theorems.hex_90.hex_6b.Thm_DirectedGlobalMincut_Sampling_tree_sampling_existence

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  obtain ⟨x, hx, hxw⟩ := edmonds_dominated_point G r w k hk hcut
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : Dominates G r (fun e => (w e : ℝ) / L) := by
    refine ⟨fun e => div_nonneg (Nat.cast_nonneg _) hL0.le, x, hx, fun e => ?_⟩
    exact (hxw e).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL0 hLk)
  obtain ⟨μ, h1, h2⟩ := tree_sampling_existence G r (fun e => (w e : ℝ) / L) hD t ht
  refine ⟨μ, h1, fun S hS hw => h2 S hS ?_⟩
  rw [← Finset.sum_div, div_lt_iff₀ hL0]
  exact hw
