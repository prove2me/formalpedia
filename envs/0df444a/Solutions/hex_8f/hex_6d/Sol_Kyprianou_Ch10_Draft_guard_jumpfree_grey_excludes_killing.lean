-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_jumpfree_grey_excludes_killing
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T10:02:55.807692+00:00
-- url     : https://prove2.me/submissions/6983be22-2638-4041-a59b-754efbf8ba36

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (q : ℝ≥0) (d : ℝ) (v : ℝ≥0), (0 : ℝ) < (q : ℝ) →
      (q : ℝ) > 2 * (|d| + (v : ℝ)) →
      ¬ Kyprianou.Ch10.GreyNearZeroDivergence
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) := by
  intro q d v hq hdom
  have hv : (0 : ℝ) ≤ (v : ℝ) := NNReal.coe_nonneg v
  have hpsi : ∀ t : ℝ≥0,
      Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) t
        = -(q : ℝ) - d * (t : ℝ) + (v : ℝ) * (t : ℝ) ^ (2 : ℕ) / 2 := by
    intro t
    have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand t z ∂
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v).jumps) = 0 := by
      simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    simp only [Kyprianou.Ch10.Mechanism.psi]
    rw [hj]
    simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
  have hsn : ∀ s : ℝ, 0 ≤ s → (Real.toNNReal s : ℝ) = s := by
    intro s hs
    rw [Real.coe_toNNReal s hs]
  have hpsi' : ∀ s : ℝ, 0 < s → s ≤ 1 →
      Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)
        = -(q : ℝ) - d * s + (v : ℝ) * s ^ (2 : ℕ) / 2 := by
    intro s hs0 hs1
    rw [hpsi]
    simp only [hsn s hs0.le]
  have hE : ∀ s : ℝ, 0 < s → s ≤ 1 →
      -(q : ℝ) - d * s + (v : ℝ) * s ^ (2 : ℕ) / 2 ≤ -(q : ℝ) / 2 := by
    intro s hs0 hs1
    have hds' : -(d * s) ≤ |d| := by
      calc -(d * s) ≤ |d * s| := neg_le_abs (d * s)
           _ = |d| * |s| := abs_mul d s
           _ = |d| * s := by rw [abs_of_nonneg hs0.le]
           _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left hs1 (abs_nonneg d)
           _ = |d| := mul_one _
    have hs2 : s ^ (2 : ℕ) ≤ 1 := by nlinarith
    have hvs : (v : ℝ) * s ^ (2 : ℕ) / 2 ≤ (v : ℝ) := by
      have h1 : (v : ℝ) * s ^ (2 : ℕ) ≤ (v : ℝ) * 1 := mul_le_mul_of_nonneg_left hs2 hv
      linarith
    have h3 : |d| + (v : ℝ) ≤ (q : ℝ) / 2 := by linarith [hdom]
    linarith [hds', hvs, h3]
  have hbound : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ENNReal.ofReal (1 / |Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)|)
        ≤ ENNReal.ofReal (1 / ((q : ℝ) / 2)) := by
    intro s hs0 hs1
    have hps := hpsi' s hs0 hs1
    have hEs := hE s hs0 hs1
    have hupp : Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)
        ≤ -(q : ℝ) / 2 := by rw [hps]; exact hEs
    have hneg : Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s) < 0 := by
      rw [hps]
      linarith [hEs]
    have habs : |Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)|
        = -(Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)) := abs_of_neg hneg
    have hlow : (q : ℝ) / 2 ≤ |Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)| := by
      rw [habs, hps]
      linarith [hEs]
    have hq2 : (0 : ℝ) < (q : ℝ) / 2 := by linarith
    have hdiv : 1 / |Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)|
        ≤ 1 / ((q : ℝ) / 2) := one_div_le_one_div_of_le hq2 hlow
    exact ENNReal.ofReal_le_ofReal hdiv
  intro hgrey
  unfold Kyprianou.Ch10.GreyNearZeroDivergence at hgrey
  have hfin : (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)
        ∂ (volume : Measure ℝ)) < ⊤ := by
    calc
      (∫⁻ s in Set.Ioc (0 : ℝ) 1,
          Kyprianou.Ch10.reciprocalAbsMechanism
            (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)
            ∂ (volume : Measure ℝ))
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (1 / ((q : ℝ) / 2)))
              ∂ (volume : Measure ℝ) := by
            apply MeasureTheory.setLIntegral_mono' measurableSet_Ioc
            intro s hs
            have hs0 : (0 : ℝ) < s := hs.1
            have hs1 : s ≤ 1 := hs.2
            rw [Kyprianou.Ch10.reciprocalAbsMechanism]
            have hneg' : Kyprianou.Ch10.Mechanism.psi
                (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s) < 0 := by
              rw [hpsi' s hs0 hs1]
              linarith [hE s hs0 hs1]
            rw [if_neg (ne_of_lt hneg')]
            exact hbound s hs0 hs1
      _ = ENNReal.ofReal (1 / ((q : ℝ) / 2)) * (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) := by
            rw [MeasureTheory.setLIntegral_const]
      _ = ENNReal.ofReal (1 / ((q : ℝ) / 2)) * ENNReal.ofReal 1 := by
            rw [Real.volume_Ioc]
            simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hnot : (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) (Real.toNNReal s)
        ∂ (volume : Measure ℝ)) ≠ ⊤ := ne_top_of_lt hfin
  exact hnot (hgrey 1 (NNReal.coe_pos.mpr (by norm_num)))
