-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageAlmostSureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:49:55.994811+00:00
-- url     : https://prove2.me/submissions/51aba0fe-6323-4782-8024-7e64008141e5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_96.hex_36.Thm_Kyprianou_Ch05_levyCoordinateMeasurableCompletion
import Theorems.hex_92.hex_12.Thm_Kyprianou_Ch05_subordinatorLaplaceNatPowV1
import Theorems.hex_14.hex_3e.Thm_Kyprianou_Ch05_finitePassageGeometricBoundV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
  ∀ x : Real, 0 < x → P {w : Omega | PassageFinite Y death x w} = 1 := by
  intro x hx
  let g : ENNReal := ∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P
  have hc : NullMeasurable (Y 1) P :=
    levyCoordinateMeasurableCompletion P Y hKilled.1.1 1
  have hm : AEStronglyMeasurable (fun w => Real.exp (-Y 1 w)) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable hc.aemeasurable.neg).aestronglyMeasurable
  have hn : ∀ᵐ w ∂P, 0 ≤ Y 1 w := by
    filter_upwards [hKilled.1.2] with w hw
    simpa [hKilled.1.1.start_zero] using hw (show (0 : NNReal) ≤ 1 by norm_num)
  have hi : Integrable (fun w => Real.exp (-Y 1 w)) P := by
    refine (integrable_const (1 : Real)).mono' hm ?_
    filter_upwards [hn] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hg : g < 1 := by
    dsimp [g]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun w => (Real.exp_pos _).le))]
    have h := hLaplaceLaw 1 1 zero_le_one
    rw [hStablePhi 1 zero_le_one, Real.one_rpow] at h
    simp only [neg_one_mul, NNReal.coe_one, one_mul] at h
    rw [h]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hb (n : Nat) (hn : 0 < n) :
      P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ g ^ n := by
    simpa only [g, ← subordinatorLaplaceNatPowV1 P Y death hKilled n] using
      finitePassageGeometricBoundV1 P Y death hKilled x n hn
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg
  have hz : P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (eventually_atTop.2 ⟨1, fun n hn => hb n (by omega)⟩)
  have ha : ∀ᵐ w ∂P, PassageFinite Y death x w :=
    ae_iff.mpr ((mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_right (by positivity))
  have he : {w : Omega | PassageFinite Y death x w} =ᵐ[P] Set.univ := by
    filter_upwards [ha] with w hw
    change PassageFinite Y death x w = True
    exact propext (iff_true_intro hw)
  rw [measure_congr he, measure_univ]
