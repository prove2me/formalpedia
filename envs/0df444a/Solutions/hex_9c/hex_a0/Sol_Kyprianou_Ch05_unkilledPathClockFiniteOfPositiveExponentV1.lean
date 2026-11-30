-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPathClockFiniteOfPositiveExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:29:39.878+00:00
-- url     : https://prove2.me/submissions/e80d3dd6-0660-40f3-853a-2f2339867b13

import Theorems.hex_4d.hex_45.Thm_Kyprianou_Ch05_killedSubordinatorUnkillV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (Phi : ℝ → ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hpos : eta < Phi 1) (x : ℝ) (hx : 0 ≤ x)
    (T : (NNReal → ℝ) → ENNReal)
    (hT : ∀ f, Monotone f → f 0 = 0 →
      T f = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    ∀ᵐ w ∂P, T (fun t => Y t w) ≠ ⊤  := by
  let D : Omega → WithTop NNReal := fun _ => ⊤
  have hD : IsKilledSubordinator P Y D 0 := killedSubordinatorUnkillV1 P Y death eta hKilled
  have hP := unkilledPassageAEFromPositiveLaplaceV1 P Y D (fun b => Phi b - eta)
    hD hLaplaceLaw (sub_pos.mpr hpos) x
  filter_upwards [hP,hKilled.1.2] with w hw hm
  have hclock := strictKilledClockFromUnkilledV1 Y D x w (T (fun t => Y t w))
    (hT _ hm (congrFun hKilled.1.1.start_zero w))
  intro hn
  apply hw
  rw [hn] at hclock
  have hDtop : D w = ⊤ := rfl
  have hh : ¬ (⊤ : ENNReal) < (D w : ENNReal) := not_lt_of_ge le_top
  rw [if_neg hh] at hclock
  exact hclock
