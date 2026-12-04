-- Prove2me | solution 1 for noncompoundCharacteristicExponentNotZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:40.345682+00:00
-- url     : https://prove2.me/submissions/7aa5ab4c-98c4-4b7e-b042-c8489b8bfab1

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * psi theta)) :
    ∃ theta : ℝ, psi theta ≠ 0 := by
  by_contra! hzero
  apply hNC
  left
  have ha (t : NNReal) : ∀ᵐ w ∂P, X t w = 0 := by
    let M := Measure.map (X t) P
    let _ : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
    have hMap : M = Measure.dirac (0 : ℝ) := by
      apply Measure.ext_of_charFun
      funext theta
      have hDir : charFun (Measure.dirac (0:ℝ)) theta = 1 := by
        rw [charFun_apply_real]
        simp
      rw [hDir,charFun_apply_real]
      change (∫ x, Complex.exp ((↑theta : ℂ) * ↑x * Complex.I) ∂Measure.map (X t) P) = _
      rw [integral_map (hX.1 t).aemeasurable (by fun_prop)]
      have he := hPsi t theta
      simp only [hzero,mul_zero,Complex.exp_zero] at he
      convert he using 1
      apply integral_congr_ae
      filter_upwards [] with w
      rw [Complex.ofReal_mul,mul_comm Complex.I]
    apply ae_iff.mpr
    have he := congrArg (fun μ : Measure ℝ => μ ({0}ᶜ : Set ℝ)) hMap
    rw [show M = Measure.map (X t) P from rfl,
      Measure.map_apply (hX.1 t) (measurableSet_singleton _).compl,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl] at he
    have hEq : X t ⁻¹' ({0}ᶜ : Set ℝ) = {a | ¬ X t a = 0} := by ext a; simp
    simpa [hEq] using he
  obtain ⟨D,hD,eval,_,hEval⟩ := markedClockCountableRightEvaluation
  letI : Countable D := hD.to_subtype
  filter_upwards [hX.2.2.2.2,ae_all_iff.mpr (fun q : D => ha q)] with w hw hz
  intro t
  have h := hEval (fun t => X t w) (fun t => (hw t).1) t
  have h0 := hEval (fun _ => (0:ℝ)) (fun _ => continuousWithinAt_const) t
  rw [show (fun q : D => X q w) = (fun _ => (0:ℝ)) from funext hz,h0] at h
  exact h.symm

