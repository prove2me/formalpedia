-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_grey_excludes_killing_killing_only
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:54:53.0816+00:00
-- url     : https://prove2.me/submissions/d0a6cf39-ddc0-441b-95ab-e398ce38f65f

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (q : ℝ≥0), 0 < q →
      ¬ Kyprianou.Ch10.GreyNearZeroDivergence
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) := by
  intro q hq
  have hq0 : (q : ℝ) ≠ 0 := by
    have hqr : (0 : ℝ) < (q : ℝ) := NNReal.coe_pos.mpr hq
    exact ne_of_gt hqr
  have hrec : ∀ s : ℝ,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s)
        = ENNReal.ofReal (1 / (q : ℝ)) := by
    intro s
    have hpsi : Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s) = -(q : ℝ) := by
      have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand (Real.toNNReal s) z ∂
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q).jumps) = 0 := by
        simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
              Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
      simp only [Kyprianou.Ch10.Mechanism.psi]
      rw [hj]
      simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
            Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    have hne : Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s) ≠ 0 := by
      rw [hpsi]
      intro hz
      have hz' : (q : ℝ) = 0 := neg_eq_zero.mp hz
      exact hq0 hz'
    rw [Kyprianou.Ch10.reciprocalAbsMechanism, if_neg hne]
    rw [hpsi]
    simp [abs_neg, abs_of_nonneg (NNReal.coe_nonneg q)]
  intro hgrey
  unfold Kyprianou.Ch10.GreyNearZeroDivergence at hgrey
  have hfin : (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s)
        ∂ (volume : Measure ℝ)) < ⊤ := by
    calc
      (∫⁻ s in Set.Ioc (0 : ℝ) 1,
          Kyprianou.Ch10.reciprocalAbsMechanism
            (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s)
            ∂ (volume : Measure ℝ))
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (1 / (q : ℝ)))
              ∂ (volume : Measure ℝ) := by
            apply MeasureTheory.setLIntegral_mono' measurableSet_Ioc
            intro s hs
            rw [hrec s]
      _ = ENNReal.ofReal (1 / (q : ℝ)) * (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) := by
            rw [MeasureTheory.setLIntegral_const]
      _ = ENNReal.ofReal (1 / (q : ℝ)) * ENNReal.ofReal 1 := by
            rw [Real.volume_Ioc]
            simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hnot : (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) (Real.toNNReal s)
        ∂ (volume : Measure ℝ)) ≠ ⊤ := ne_top_of_lt hfin
  exact hnot (hgrey 1 (NNReal.coe_pos.mpr (by norm_num)))
