-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.near_zero_divergence_implies_no_killing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T08:57:20.198254+00:00
-- url     : https://prove2.me/submissions/14409999-1a96-42bf-b845-34f1ea77c814

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

/-- For continuous branching mechanisms, a killing coefficient bounded
away from zero at the origin would make the local reciprocal integrable. -/
theorem solution
    (T : Mechanism.Parameters)
    (hc : ContinuousAt (Mechanism.psi T) 0)
    (h : GreyNearZeroDivergence T) : T.killing = 0 := by
  by_contra hk
  have hkpos : (0 : ℝ) < (T.killing : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hk)
  have hzero : Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand]
  have hlim : Tendsto (Mechanism.psi T) (𝓝[>] (0 : Time)) (𝓝 (-(T.killing : ℝ))) := by
    rw [← hzero]
    exact hc.continuousWithinAt
  have hEv : ∀ᶠ s in 𝓝[>] (0 : Time),
      Mechanism.psi T s < -((T.killing : ℝ) / 2) :=
    hlim.eventually_lt_const (by linarith)
  obtain ⟨b, hb, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  let a : Time := b / 2
  have ha : 0 < a := div_pos hb (by norm_num)
  have hab : a < b := div_lt_self hb (by norm_num)
  let C : Mass := ENNReal.ofReal (1 / ((T.killing : ℝ) / 2))
  have hInt :
      (∫⁻ s in Ioc (0 : ℝ) (a : ℝ), reciprocalAbsMechanism T (Real.toNNReal s))
        ≤ ∫⁻ _s in Ioc (0 : ℝ) (a : ℝ), C := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht : Real.toNNReal s ∈ Ioo (0 : Time) b := by
      constructor
      · exact Real.toNNReal_pos.mpr hs.1
      · change (Real.toNNReal s : ℝ) < (b : ℝ)
        rw [Real.coe_toNNReal _ hs.1.le]
        exact hs.2.trans_lt (by exact_mod_cast hab)
    have hψ : Mechanism.psi T (Real.toNNReal s) < -((T.killing : ℝ) / 2) := hbound ht
    have hneg : Mechanism.psi T (Real.toNNReal s) < 0 := by linarith
    rw [reciprocalAbsMechanism, if_neg hneg.ne]
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (by positivity) (by rw [abs_of_neg hneg]; linarith)
  have hFin :
      (∫⁻ _s in Ioc (0 : ℝ) (a : ℝ), C) < ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact (hInt.trans_lt hFin).ne (h a ha)
