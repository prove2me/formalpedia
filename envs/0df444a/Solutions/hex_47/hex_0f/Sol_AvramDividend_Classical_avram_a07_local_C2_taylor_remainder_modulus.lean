-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_local_C2_taylor_remainder_modulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:15:13.165644+00:00
-- url     : https://prove2.me/submissions/7933ccae-ebd0-430d-9efe-f6c9f1d03c01

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter Topology
noncomputable section

theorem solution
    (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ Icc l u, ∀ y ∈ Icc l u, dist y z < δ →
        |v y - v z - deriv v z * (y-z) -
          iteratedDeriv 2 v z * (y-z)^2 / 2| ≤ ε * (y-z)^2 := by
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hc₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hc₂.mono hband)
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz y hy hclose
  by_cases hne : z = y
  · subst y
    simp
  have hsegband : uIcc z y ⊆ Icc l u := by
    intro r hr
    change min z y ≤ r ∧ r ≤ max z y at hr
    exact ⟨(le_min hz.1 hy.1).trans hr.1, hr.2.trans (max_le hz.2 hy.2)⟩
  have hseg : ContDiffOn ℝ 2 v (uIcc z y) := hv.mono (hsegband.trans hband)
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hseg
  have hξbounds : min z y < ξ ∧ ξ < max z y := by
    simpa only [Set.uIoo, Set.mem_Ioo] using hξ
  have hξband : ξ ∈ Icc l u :=
    hsegband ⟨hξbounds.1.le, hξbounds.2.le⟩
  have hdistle : dist ξ z ≤ dist y z := by
    rcases le_total z y with hzy | hyz
    · have hzξ : z ≤ ξ := by
        simpa [min_eq_left hzy] using hξbounds.1.le
      have hξy : ξ ≤ y := by
        simpa [max_eq_right hzy] using hξbounds.2.le
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzξ),
        abs_of_nonneg (sub_nonneg.mpr hzy)]
      linarith
    · have hyξ : y ≤ ξ := by
        simpa [min_eq_right hyz] using hξbounds.1.le
      have hξz : ξ ≤ z := by
        simpa [max_eq_left hyz] using hξbounds.2.le
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hξz),
        abs_of_nonpos (sub_nonpos.mpr hyz)]
      linarith
  have hosc := hmod ξ hξband z hz (hdistle.trans_lt hclose)
  have hosc' : |iteratedDeriv 2 v ξ - iteratedDeriv 2 v z| < ε := by
    simpa [Real.dist_eq] using hosc
  have hUD : UniqueDiffOn ℝ (uIcc z y) := uniqueDiffOn_Icc (by grind)
  have hd := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hband hz))).differentiableAt (by norm_num)
  have hder : derivWithin v (uIcc z y) z = deriv v z :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (hUD z left_mem_uIcc)
  have hpoly : taylorWithinEval v 1 (uIcc z y) z y =
      v z + deriv v z * (y-z) := by
    rw [show (1 : ℕ) = 0+1 by norm_num, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [hder, smul_eq_mul, mul_comm]
  have hT : v y - (v z + deriv v z * (y-z)) =
      iteratedDeriv 2 v ξ * (y-z)^2 / 2 := by
    rw [hpoly] at hTaylor
    norm_num at hTaylor ⊢
    exact hTaylor
  have hsq : 0 ≤ (y-z)^2 := sq_nonneg _
  calc
    _ = |(iteratedDeriv 2 v ξ - iteratedDeriv 2 v z) * (y-z)^2 / 2| := by
      congr 1
      linarith
    _ = |iteratedDeriv 2 v ξ - iteratedDeriv 2 v z| * (y-z)^2 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hsq]
      norm_num
    _ ≤ ε * (y-z)^2 := by
      have hm := mul_le_mul_of_nonneg_right hosc'.le hsq
      nlinarith
