-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:16:56.761783+00:00
-- url     : https://prove2.me/submissions/ff7996b0-0bb5-4f18-85ea-ceb01f8033fb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (hk : Measurable kill)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (s q : Time) :
    let G (w : Ω) : ℝ := if (s : Mass) < kill w then
      Real.exp (-((q : ℝ) * (X.path s w - x))) else 0
    Integrable G (X.law x) ∧ (∫ w, G w ∂X.law x) =
      Real.exp ((s : ℝ) * Mechanism.psi T q) := by
  let G (w : Ω) : ℝ := if (s : Mass) < kill w then
    Real.exp (-((q : ℝ) * (X.path s w - x))) else 0
  have hm : Measurable G := by
    exact (Real.continuous_exp.measurable.comp
      (((X.coordinate_measurable s).sub_const x).const_mul _).neg).piecewise
      (measurableSet_lt measurable_const hk) measurable_const
  have h0 : 0 ≤ᵐ[X.law x] G := Eventually.of_forall fun w => by
    dsimp [G]
    split <;> positivity
  have hL : (∫⁻ w, ENNReal.ofReal (G w) ∂X.law x) =
      ENNReal.ofReal (Real.exp ((s : ℝ) * Mechanism.psi T q)) := by
    convert hExp x s q using 1
    apply lintegral_congr
    intro w
    by_cases hw : (s : Mass) < kill w <;> simp [G,hw]
  change Integrable G (X.law x) ∧ _ = _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).mp
    (hL ▸ ENNReal.ofReal_ne_top),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable,
    hL,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
