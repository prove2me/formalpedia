-- Prove2me | solution 1 for Kyprianou.Ch05.passageZeroExponentMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:48:18.009302+00:00
-- url     : https://prove2.me/submissions/410ba188-70f9-4f7f-a358-7ff60b6f38c4

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Theorems.hex_08.hex_1a.Thm_Kyprianou_Ch05_unkilledPassageFinite_nullMeasurable
import Theorems.hex_f3.hex_a6.Thm_Kyprianou_Ch05_unkilledPassageFinite_iff_nat
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 < x)
    (hc : alpha + Phi beta = 0) :
      (beta = 0 → exponentialFirstPassageMoment P Y death alpha beta x =
        (P {w : Omega | PassageFinite Y death x w}).toReal) ∧
      (0 < beta → exponentialFirstPassageMoment P Y death alpha beta x = 0) := by
  have hp : 0 ≤ Phi beta := passageExponentGeKillingV1 0 d Pi Phi hTriplet beta hb
  have ha0 : alpha = 0 := by linarith
  have hp0 : Phi beta = 0 := by linarith
  constructor
  · intro hbeta
    subst alpha
    subst beta
    unfold exponentialFirstPassageMoment
    simp only [neg_zero, zero_mul, sub_zero, Real.exp_zero]
    change (∫ w, ({w : Omega | PassageFinite Y death x w}).indicator
      (fun _ => (1 : ℝ)) w ∂P) = _
    rw [integral_indicator₀ (unkilledPassageFinite_nullMeasurable P Y death hKilled x)]
    simp [Measure.real]
  · intro hbpos
    have hmean (n : ℕ) : (∫ w, Real.exp (-beta * Y (n : NNReal) w) ∂P) = 1 := by
      rw [hLaplaceLaw _ beta hb, hp0]
      simp
    have hz := subordinator_zero_of_unitLaplace P Y hKilled.1.1 hKilled.1.2
      beta hbpos hmean
    unfold exponentialFirstPassageMoment
    have he : (fun w : Omega => if PassageFinite Y death x w then
        Real.exp (-alpha * (passageFiniteTime Y death x w : ℝ) -
          beta * Y (passageFiniteTime Y death x w) w) else 0) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hz, hKilled.1.2] with w hw hm
      have hn : ¬ PassageFinite Y death x w := by
        rw [unkilledPassageFinite_iff_nat Y death (hKilled.2.2.2.1 rfl) x w hm]
        simp [hw, not_lt.mpr hx.le]
      simp [hn]
    rw [integral_congr_ae he]
    simp
