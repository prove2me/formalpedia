-- Prove2me | solution 1 for Kyprianou.Ch05.exercise52CorrectedXPassageAlmostSureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:06:53.713988+00:00
-- url     : https://prove2.me/submissions/5807f631-795f-4d6d-ade6-292f86e44a08

import Theorems.hex_ca.hex_4d.Thm_Kyprianou_Ch05_exercise52IntegratedTailProbabilityV1
import Theorems.hex_42.hex_14.Thm_Kyprianou_Ch05_exercise52IntegratedTailSupportV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Exercise 5.2 (corrected), part (a-ii): the comparison subordinator crosses every positive level almost surely. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y X Xleft : NNReal → Omega → Real)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hLevy : ProbabilityTheory.IsLevyProcess Y P)
    (hLK : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hPositiveJumps : triplet.levyMeasure (Set.Iio 0) = 0)
    (hDownwardDrift : ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => Y t omega) atTop atBot)
    (m : Real)
    (hM : m =
       ∫ z in Set.Ioi (0 : Real),
         (triplet.levyMeasure (Set.Ioi z)).toReal ∂volume)
    (hMPositive : 0 < m)
    (F : Measure Real)
    (hJumpLaw : F = ascendingRecordJumpDistribution
      triplet.levyMeasure m)
    (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hXCompoundPoisson : ∀ (t : NNReal) (theta : Real),
        0 ≤ theta →
          (∫ omega, Real.exp (-theta*X t omega) ∂P) =
            Real.exp (-(t : Real) *
              (∫ z in Set.Ioi 0,
                (1-Real.exp (-theta*z)) ∂F)))
    (hLeftX : IsLeftLimitVersion P X Xleft)
    :
  ∀ x : Real, 0 < x →
      (P {omega : Omega | PassageFinite X deathX x omega}).toReal = 1 := by
  classical
  subst F
  let F := ascendingRecordJumpDistribution triplet.levyMeasure m
  have : IsProbabilityMeasure F :=
    Kyprianou.Ch05.exercise52IntegratedTailProbabilityV1 _ _ hMPositive hM
  have hs : F (Set.Iic (0 : ℝ)) = 0 :=
    (Kyprianou.Ch05.exercise52IntegratedTailSupportV1 _ _ inferInstance).1
  have hfull : F (Set.Ioi (0 : ℝ)) = 1 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (by simp [hs]), hs]
    simp
  let Phi : ℝ → ℝ := fun theta => ∫ z in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-theta * z)) ∂F
  have hpos : 0 < Phi 1 := by
    change 0 < ∫ z, (1 - Real.exp (-(1 : ℝ) * z)) ∂(F.restrict (Set.Ioi 0))
    have hm : Measurable (fun z : ℝ => 1 - Real.exp (-(1 : ℝ) * z)) :=
      (measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)))
    have ha : ∀ᵐ z ∂F.restrict (Set.Ioi (0 : ℝ)), 0 < (1 - Real.exp (-(1 : ℝ) * z)) := by
      filter_upwards [ae_restrict_mem (μ := F) measurableSet_Ioi] with z hz
      have hz' : 0 < z := hz
      have hn : -(1 : ℝ) * z < 0 := by linarith
      exact sub_pos.mpr (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hn)
    have hi : Integrable (fun z : ℝ => 1 - Real.exp (-(1 : ℝ) * z))
        (F.restrict (Set.Ioi 0)) := by
      apply Integrable.of_bound hm.aestronglyMeasurable 1
      filter_upwards [ha] with z hz
      rw [Real.norm_eq_abs, abs_of_pos hz]
      exact sub_le_self _ (Real.exp_pos _).le
    rw [integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ h => h.le) hi]
    have hall : (Function.support (fun z : ℝ => 1 - Real.exp (-(1 : ℝ) * z))) =ᵐ[F.restrict (Set.Ioi 0)] Set.univ := by
      filter_upwards [ha] with z hz
      apply propext
      change (1 - Real.exp (-(1 : ℝ) * z) ≠ 0) ↔ True
      exact iff_true_intro (ne_of_gt hz)
    rw [measure_congr hall, Measure.restrict_apply_univ, hfull]
    exact zero_lt_one
  intro x hx
  have hae := Kyprianou.Ch05.unkilledPassageAEFromPositiveLaplaceV1 P X deathX
    Phi hX hXCompoundPoisson hpos x
  have heq : {w : Omega | PassageFinite X deathX x w} =ᵐ[P] Set.univ := by
    filter_upwards [hae] with w hw
    apply propext
    change PassageFinite X deathX x w ↔ True
    exact iff_true_intro hw
  rw [measure_congr heq]
  simp



