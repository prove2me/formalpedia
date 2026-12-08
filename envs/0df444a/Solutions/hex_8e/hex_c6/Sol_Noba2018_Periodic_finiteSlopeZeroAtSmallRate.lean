-- Prove2me | solution 1 for Noba2018.Periodic.finiteSlopeZeroAtSmallRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:22.73396+00:00
-- url     : https://prove2.me/submissions/92331c39-f342-49f0-bb0a-2da06619ab5d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hs : 0 ≤ derivZeroPlus W)
    (hfinite : derivZeroPlus W < ⊤) (hα : 0 < phi L q)
    (hθ : Tendsto (fun r => phi L (q+r)) (𝓝[>] (0 : ℝ)) (𝓝 (phi L q)))
    (hzero : ∀ r > 0, ¬ hPositiveAtZero L q r W → candidate L q r W = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0 := by
  let D := (derivZeroPlus W).toReal
  have hD : (D : EReal) = derivZeroPlus W :=
    EReal.coe_toReal hfinite.ne (ne_of_gt (lt_of_lt_of_le (by simp) hs))
  have hr0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun r => (phi L (q+r))^2-r*(D+phi L (q+r)*W 0))
      (𝓝[>] (0 : ℝ)) (𝓝 ((phi L q)^2)) := by
    simpa only [id_eq, zero_mul, sub_zero] using
      ((hθ.pow 2).sub (hr0.mul ((hθ.mul_const (W 0)).const_add D)))
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0),
    ht.eventually (Ioi_mem_nhds (pow_pos hα 2))] with r hr hp
  apply hzero r hr
  unfold hPositiveAtZero
  rw [← hD, EReal.coe_lt_coe_iff]
  have hr' : 0 < r := hr
  change 0 < (phi L (q+r))^2-r*(D+phi L (q+r)*W 0) at hp
  apply not_lt.mpr
  have hh : D+phi L (q+r)*W 0 ≤ (phi L (q+r))^2/r :=
    (le_div_iff₀ hr').2 (by linarith [mul_comm r (D+phi L (q+r)*W 0)])
  linarith

#print axioms solution
