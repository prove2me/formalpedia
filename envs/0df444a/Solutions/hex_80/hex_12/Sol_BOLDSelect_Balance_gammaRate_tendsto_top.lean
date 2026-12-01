-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_tendsto_top
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:14:08.74869+00:00
-- url     : https://prove2.me/submissions/7407e60c-3f69-4f9b-9c45-4c218e24761c

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (a b : Fin M → ℝ)
    (hA1 : Assumption1 Fam a b) (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (μx μy : ℝ) (hne : μx ≠ μy) (hμx : μx ∈ Set.Ioo (a x) (b x)) (hμy : μy ∈ Set.Ioo (a y) (b y))
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by
  set g := |μx - μy| / 4 with hg
  have hgpos : 0 < g := by have := abs_pos.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨cx, hcx, hx⟩ := hA1 x g hgpos
  obtain ⟨cy, hcy, hy⟩ := hA1 y g hgpos
  set c := min cx cy
  have hc : 0 < c := lt_min hcx hcy
  -- eventually the means are in H and far apart
  have hIx : ∀ᶠ n in atTop, θ n x ∈ Set.Icc (a x) (b x) ∧ |θ n x - μx| < g :=
    (hθx.eventually (Icc_mem_nhds hμx.1 hμx.2)).and
      (hθx.eventually (Metric.ball_mem_nhds μx hgpos))
  have hIy : ∀ᶠ n in atTop, θ n y ∈ Set.Icc (a y) (b y) ∧ |θ n y - μy| < g :=
    (hθy.eventually (Icc_mem_nhds hμy.1 hμy.2)).and
      (hθy.eventually (Metric.ball_mem_nhds μy hgpos))
  have hlow : ∀ᶠ n in atTop, (min (N n x) (N n y) : ℝ≥0∞) * ENNReal.ofReal c ≤
      gammaRate Fam (N n) (θ n) x y := by
    filter_upwards [hIx, hIy] with n ⟨hxH, hxd⟩ ⟨hyH, hyd⟩
    set u := root Fam (N n) (θ n) x y
    have hfar : g < |u - θ n x| ∨ g < |u - θ n y| := by
      by_contra h
      push Not at h
      have h4 : |μx - μy| ≤ |u - θ n x| + |u - θ n y| + |θ n x - μx| + |θ n y - μy| := by
        calc |μx - μy| = |(u - θ n y) - (u - θ n x) - (θ n x - μx) + (θ n y - μy)| := by ring_nf
          _ ≤ _ := by
            refine (abs_add_le _ _).trans ?_
            refine add_le_add ?_ le_rfl
            refine (abs_sub _ _).trans ?_
            refine add_le_add ?_ le_rfl
            refine (abs_sub _ _).trans ?_
            rw [add_comm]
      have : |μx - μy| < 4 * g := by
        linarith [h.1, h.2, hxd, hyd]
      rw [hg] at this; linarith
    unfold gammaRate
    rcases hfar with hfx | hfy
    · have hI : ENNReal.ofReal c ≤ rateE Fam x u (θ n x) := by
        unfold rateE
        have := (hx (θ n x) hxH u hfx).1
        have h2 : ((c : ℝ) : EReal) ≤ rateI Fam x u (θ n x) := le_trans (by exact_mod_cast min_le_left cx cy) this
        calc ENNReal.ofReal c = ((c : ℝ) : EReal).toENNReal := by simp
          _ ≤ _ := EReal.toENNReal_le_toENNReal h2
      calc (min (N n x) (N n y) : ℝ≥0∞) * ENNReal.ofReal c ≤ (N n x : ℝ≥0∞) * rateE Fam x u (θ n x) := by
            gcongr; exact_mod_cast min_le_left _ _
        _ ≤ _ := le_self_add
    · have hI : ENNReal.ofReal c ≤ rateE Fam y u (θ n y) := by
        unfold rateE
        have := (hy (θ n y) hyH u hfy).1
        have h2 : ((c : ℝ) : EReal) ≤ rateI Fam y u (θ n y) := le_trans (by exact_mod_cast min_le_right cx cy) this
        calc ENNReal.ofReal c = ((c : ℝ) : EReal).toENNReal := by simp
          _ ≤ _ := EReal.toENNReal_le_toENNReal h2
      calc (min (N n x) (N n y) : ℝ≥0∞) * ENNReal.ofReal c ≤ (N n y : ℝ≥0∞) * rateE Fam y u (θ n y) := by
            gcongr; exact_mod_cast min_le_right _ _
        _ ≤ _ := le_add_self
  have hmin : Tendsto (fun n => (min (N n x) (N n y) : ℝ≥0∞) * ENNReal.ofReal c) atTop (𝓝 ⊤) := by
    have h1 : Tendsto (fun n => min (N n x) (N n y)) atTop atTop := tendsto_atTop.2 fun k =>
      ((tendsto_atTop.1 hNx k).and (tendsto_atTop.1 hNy k)).mono fun n h => le_min h.1 h.2
    have h2 : Tendsto (fun n => ((min (N n x) (N n y) : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_nat_nhds_top.comp h1
    have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal c) h2 (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.top_mul (by simpa using hc)] at this
    refine this.congr fun n => ?_
    rw [Monotone.map_min (Nat.mono_cast (α := ℝ≥0∞))]
  exact tendsto_nhds_top_mono hmin hlow
