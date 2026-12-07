-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:52:16.248229+00:00
-- url     : https://prove2.me/submissions/67b71eb5-b000-4f07-836e-169568b8bca4

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Theorems.hex_70.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_uniform_section_moment_implies_product_integrability
import Theorems.hex_94.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_driver_exponential_test_has_finite_real_moment

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (q : Time) :
    let Q := X.law 0
    let G (u : ℝ × ξ) :=
      let t := Real.toNNReal u.1
      if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
    Measurable G ∧ (∀ t, Integrable (fun z => G (t,z)) Q) ∧
    (∀ a b : ℝ, Integrable G ((volume.restrict (Ioc a b)).prod Q)) := by
  let Q := X.law 0
  let V (t : Time) (z : ξ) : ℝ × ℝ := if (t : Mass) < ζ z then (X.path t z,0) else (0,1)
  let W (t : Time) (z : ξ) :=
    if (t : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path t z)) else 0
  let G (u : ℝ × ξ) := W (Real.toNNReal u.1) u.2
  letI : IsProbabilityMeasure Q := X.probability 0
  have hW : Measurable (fun p : Time × ξ => W p.1 p.2) :=
    (Real.continuous_exp.measurable.comp (hXJ.const_mul _).neg).piecewise
      (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
        (hζ.comp measurable_snd)) measurable_const
  have hG : Measurable G := hW.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hc (t : Time) : Integrable (W t) Q ∧
      (∫ z, W t z ∂Q) = Real.exp ((t : ℝ) * Mechanism.psi T q) := by
    simpa [Q,W] using Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment X ζ hζ T hExp 0 t q
  have hn (t : Time) (z : ξ) : 0 ≤ W t z := by dsimp [W]; split <;> positivity
  have hJ (a b : ℝ) : Integrable G ((volume.restrict (Ioc a b)).prod Q) := by
    let I := volume.restrict (Ioc a b)
    letI : IsFiniteMeasure I := ⟨by
      simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
    refine Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability I Q G hG
      (Real.exp (|(Mechanism.psi T q)| * ((Real.toNNReal b : Time) : ℝ)))
      (Eventually.of_forall fun t => (hc (Real.toNNReal t)).1) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    have eNorm (z : ξ) : ‖G (t,z)‖ = W (Real.toNNReal t) z := Real.norm_of_nonneg (hn _ _)
    simp_rw [eNorm]
    rw [(hc (Real.toNNReal t)).2]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ((Real.toNNReal t : Time) : ℝ) * |Mechanism.psi T q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.toNNReal t).coe_nonneg
      _ ≤ _ := by
        rw [mul_comm ((Real.toNNReal t : Time) : ℝ)]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (Real.toNNReal_mono ht.2)) (abs_nonneg _)
  exact ⟨hG,fun t => (hc (Real.toNNReal t)).1,hJ⟩
