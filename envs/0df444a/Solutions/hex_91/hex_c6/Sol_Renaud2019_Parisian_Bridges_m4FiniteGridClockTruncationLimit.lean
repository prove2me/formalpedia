-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteGridClockTruncationLimit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:07:49.412631+00:00
-- url     : https://prove2.me/submissions/e4bfbccc-636a-4883-9170-1a07e9ae6bb3

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- If every bounded physical interval is eventually covered by the
finite grid horizons, passing-level clock convergence persists after
truncating to those horizons. -/

theorem solution (g : ℕ → ℕ → ℝ≥0∞) (r : ℕ → ℕ → Prop) (N : ℕ → ℕ)
    (T : ℝ≥0∞)
    (hT : Tendsto (fun n => ⨅ (k : ℕ) (_ : r n k), g n k) atTop (𝓝 T))
    (hN : ∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ n in atTop, ∀ k, g n k < b → k < N n) :
    Tendsto (fun n => ⨅ (k : ℕ) (_ : k < N n ∧ r n k), g n k) atTop (𝓝 T) := by
  have hJI : ∀ n, (⨅ (k : ℕ) (_ : r n k), g n k) ≤ ⨅ (k : ℕ) (_ : k < N n ∧ r n k), g n k := by
    intro n
    exact le_iInf fun k => le_iInf fun hk => iInf₂_le k hk.2
  rcases eq_or_ne T ⊤ with rfl | hTt
  · exact tendsto_nhds_top_mono hT (Filter.Eventually.of_forall hJI)
  · have hb : T < T + 1 := ENNReal.lt_add_right hTt one_ne_zero
    have hbt : T + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hTt, ENNReal.one_lt_top⟩
    refine hT.congr' ?_
    filter_upwards [hT.eventually (gt_mem_nhds hb), hN (T+1) hbt] with n hn hNn
    refine le_antisymm (hJI n) (le_of_forall_gt fun c hc => ?_)
    have hmin : (⨅ (k : ℕ) (_ : r n k), g n k) < min c (T+1) := lt_min hc hn
    obtain ⟨k, hk⟩ := iInf_lt_iff.1 hmin
    obtain ⟨hrk, hgk⟩ := iInf_lt_iff.1 hk
    have hkN : k < N n := hNn k (lt_of_lt_of_le hgk (min_le_right _ _))
    exact lt_of_le_of_lt (iInf₂_le k ⟨hkN, hrk⟩) (lt_of_lt_of_le hgk (min_le_left _ _))
#print axioms solution
