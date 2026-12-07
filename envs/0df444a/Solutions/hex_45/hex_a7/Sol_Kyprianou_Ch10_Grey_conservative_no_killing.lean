-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.conservative_no_killing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T08:56:50.014764+00:00
-- url     : https://prove2.me/submissions/35efb94f-44ff-4c28-99ff-a5327d753f09

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory Set
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

/-- At Laplace parameter zero the extended transform detects finite mass.
If the law is conservative, the cumulant launched from zero vanishes and
its ODE at time zero forces the killing coefficient to vanish. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hc : ConservativePopulation Y) :
    T.killing = 0 := by
  rcases hT with ⟨u, hu, hlap⟩
  have hLaplace : ∀ t : Time, laplace Y 1 t 0 = 1 := by
    intro t
    unfold laplace
    have hm : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
      (Y.measurable_coordinate t (measurableSet_singleton (⊤ : Mass))).compl
    have hEq : (fun ω => expNegMass 0 (Y.process t ω)) =
        Set.indicator {ω | Y.process t ω ≠ ⊤} (1 : Ω → Mass) := by
      funext ω
      by_cases hfin : Y.process t ω = ⊤ <;> simp [hfin, expNegMass]
    rw [hEq, lintegral_indicator_one hm, hc 1 t]
  have hZero : ∀ t : ℝ, 0 ≤ t → u t 0 = 0 := by
    intro t ht
    have hcast : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht
    have h := hlap 1 (Real.toNNReal t) 0
    rw [hLaplace, hcast] at h
    have h' : ENNReal.ofReal (Real.exp (-(Real.toNNReal (u t 0) : ℝ))) = 1 := by
      simpa [expNegMass] using h.symm
    have h'' : -((Real.toNNReal (u t 0) : ℝ)) = 0 :=
      Real.exp_injective (by simpa using ENNReal.ofReal_eq_one.mp h')
    rwa [Real.coe_toNNReal _ (hu.2 t ht 0).1, neg_eq_zero] at h''
  have hDer := (hu.2 0 le_rfl 0).2
  have hConst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (-(Mechanism.psi T (Real.toNNReal (u 0 0)))) (Ici (0 : ℝ)) 0 :=
    hDer.congr_of_mem (fun t ht => (hZero t ht).symm) self_mem_Ici
  have hEq := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ))
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici) hConst
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Ici (0 : ℝ)))
  have hkill : (T.killing : ℝ) = 0 := by
    simpa [hZero 0 le_rfl, Mechanism.psi, Mechanism.jumpIntegrand] using hEq
  exact_mod_cast hkill
