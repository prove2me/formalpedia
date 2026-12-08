-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_continuous_stopped_payoff_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:32:46.424934+00:00
-- url     : https://prove2.me/submissions/8d9a9c4a-40e0-4dcf-8d27-27561baa4e6a

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

open Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (T : ℕ → ℝ≥0∞) (T₀ : ℝ≥0∞)
    (hT : Tendsto T atTop (𝓝 T₀)) (hge : ∀ n : ℕ, T₀ ≤ T n)
    (U : ℕ → ℝ≥0 → ℝ) (U₀ : ℝ≥0 → ℝ)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hU : ∀ n t, ‖U n t - U₀ t‖ ≤ b n)
    (hR : ContinuousWithinAt U₀ (Ici T₀.toNNReal) T₀.toNNReal)
    (q S K : ℝ) :
    Tendsto (fun n => if T n = ⊤ then 0 else
        Real.exp (-q*(T n).toReal)*(S+K*U n (T n).toNNReal))
      atTop (𝓝 (if T₀ = ⊤ then 0 else
        Real.exp (-q*T₀.toReal)*(S+K*U₀ T₀.toNNReal))) := by
  by_cases h : T₀ = ⊤
  · have H (n : ℕ) : T n = ⊤ := top_le_iff.mp (by simpa [h] using hge n)
    simpa [H,h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · rw [if_neg h]
    have hn : ∀ᶠ n in atTop, T n ≠ ⊤ := by
      have H : ∀ᶠ n in atTop, T n < ⊤ := hT (Iio_mem_nhds (lt_top_iff_ne_top.mpr h))
      exact H.mono (fun n hh => lt_top_iff_ne_top.mp hh)
    have hTN : Tendsto (fun n => (T n).toNNReal) atTop (𝓝 T₀.toNNReal) :=
      (ENNReal.tendsto_toNNReal h).comp hT
    have hg : ∀ᶠ n in atTop, (T n).toNNReal ∈ Ici T₀.toNNReal :=
      hn.mono fun n hN => ENNReal.toNNReal_mono hN (hge n)
    have hr := hR.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hTN,hg⟩)
    have hErr : Tendsto (fun n => U n (T n).toNNReal - U₀ (T n).toNNReal) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hU n _) hb
    have hConv := hErr.add hr
    have hh : Tendsto (fun n => U n (T n).toNNReal) atTop (𝓝 (U₀ T₀.toNNReal)) := by
      convert hConv using 1
      · funext n
        simp
      · simp
    have hd := Real.continuous_exp.continuousAt.tendsto.comp
      ((ENNReal.continuousAt_toReal h).tendsto.comp hT |>.const_mul (-q))
    have hprod := hd.mul ((hh.const_mul K).const_add S)
    apply hprod.congr'
    exact hn.mono (fun n H => by simp [H,Function.comp_def])
