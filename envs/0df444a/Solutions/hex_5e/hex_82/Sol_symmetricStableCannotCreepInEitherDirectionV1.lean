-- Prove2me | solution 1 for symmetricStableCannotCreepInEitherDirectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:24:53.001398+00:00
-- url     : https://prove2.me/submissions/e5f4a14d-0f35-429d-869b-1f15f520bbd3

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_c6.hex_d0.Thm_Kyprianou_Ch07_exercise7_6_GaussianAndTwoSidedCreeping
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Tactic
import Theorems.hex_e1.hex_10.Thm_Kyprianou_Ch04_exercise49RationalClockEqV3
import Theorems.hex_39.hex_25.Thm_Kyprianou_Ch04_exercise49RationalClockMeasurableV3
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open ProbabilityTheory MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem realRightContinuousCreepingBorelTestV1 (x : ℝ) :
    ∃ A : Set (NNReal → ℝ), MeasurableSet A ∧
      ∀ H : NNReal → ℝ, H 0 ≤ x → (∀ t : NNReal, ContinuousWithinAt H (Ici t) t) →
      (H ∈ A ↔ PassageFinite (fun t (_ : Unit) => H t) (fun _ => ⊤) x () ∧
          passageOvershoot (fun t (_ : Unit) => H t) (fun _ => ⊤) x () = 0) := by
  classical
  let Z (t : NNReal) (w : NNReal → ℝ) : ℝ := x - w t
  have hZm (t : NNReal) : Measurable (Z t) :=
    measurable_const.sub (measurable_pi_apply t)
  let Q (w : NNReal → ℝ) := ⨅ q : ℚ, if 0 < (q : ℝ) ∧ Z (Real.toNNReal q) w < 0 then
      (↑(Real.toNNReal q) : WithTop NNReal) else ⊤
  have hQ : Measurable Q := Kyprianou.Ch04.exercise49RationalClockMeasurableV3 Z hZm
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let A : Set (NNReal → ℝ) := {w | Q w ≠ ⊤} ∩ {w | E (w,(Q w).untopD 0) = x}
  refine ⟨A,(measurableSet_eq_fun hQ measurable_const).compl.inter
    (measurableSet_eq_fun (hEm.comp (measurable_id.prodMk
      ((WithTop.measurable_untopD 0).comp hQ))) measurable_const),?_⟩
  intro H h0 hR
  have hRight (t : NNReal) : ContinuousWithinAt (fun u => Z u H) (Ici t) t :=
    continuousWithinAt_const.sub (hR t)
  let Y : NNReal → Unit → ℝ := fun t _ => H t
  let B := strictUpcrossing Y (fun _ => ⊤) x ()
  have hEq : B = Q H := by
    unfold Q
    rw [← Kyprianou.Ch04.exercise49RationalClockEqV3 (fun u => Z u H) (sub_nonneg.mpr h0) hRight]
    unfold B strictUpcrossing
    apply congrArg sInf
    ext a
    constructor
    · rintro ⟨t,⟨ht0,_,hy⟩,rfl⟩
      exact ⟨t,rfl,ht0,sub_neg.mpr hy⟩
    · rintro ⟨t,rfl,ht0,ht⟩
      exact ⟨t,⟨ht0,WithTop.coe_lt_top _,sub_neg.mp ht⟩,rfl⟩
  change (Q H ≠ ⊤ ∧ E (H,(Q H).untopD 0) = x) ↔
    (B ≠ ⊤ ∧ H (B.untopD 0) - x = 0)
  rw [← hEq,hE H hR,sub_eq_zero]

private theorem realLevyWholePathLawDeterminesCreepingV1
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : NNReal → Ω → ℝ) (Y : NNReal → Ω' → ℝ)
    (hX : IsRealLevyProcess P X) (hY : IsRealLevyProcess P' Y)
    (x : ℝ) (hx : 0 ≤ x)
    (hLaw : P.map (fun w t => X t w) = P'.map (fun w t => Y t w)) :
    creepingProbability P X (fun _ => ⊤) x =
      creepingProbability P' Y (fun _ => ⊤) x := by
  obtain ⟨A,hAm,hA⟩ := realRightContinuousCreepingBorelTestV1 x
  have hp : (fun w t => X t w) ⁻¹' A =ᵐ[P] {w | PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0} := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hr
    exact propext (hA (fun t => X t w) (h0 ▸ hx) (fun t => (hr t).1))
  have hq : (fun w t => Y t w) ⁻¹' A =ᵐ[P'] {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w = 0} := by
    filter_upwards [hY.2.1,hY.2.2.2.2] with w h0 hr
    exact propext (hA (fun t => Y t w) (h0 ▸ hx) (fun t => (hr t).1))
  unfold creepingProbability
  rw [← measure_congr hp,← measure_congr hq,← Measure.map_apply (measurable_pi_lambda _ hX.1) hAm,
    ← Measure.map_apply (measurable_pi_lambda _ hY.1) hAm,hLaw]

private theorem evenCharacteristicExponentGivesReflectionPathLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (Ψ : ℝ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ) * Ψ θ))
    (hEven : ∀ θ, Ψ (-θ) = Ψ θ) :
    P.map (fun w t => X t w) = P.map (fun w t => -X t w) := by
  let Y (t : NNReal) (w : Ω) := -X t w
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  apply Kyprianou.Ch06.Bridges.realSourceWholePathLawEq P P X Y hX hY
  intro t
  letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
  letI : IsProbabilityMeasure (P.map (Y t)) := Measure.isProbabilityMeasure_map (hY.1 t).aemeasurable
  apply Measure.ext_of_charFun
  funext θ
  rw [charFun_apply_real,charFun_apply_real,integral_map (hX.1 t).aemeasurable (by fun_prop),
    integral_map (hY.1 t).aemeasurable (by fun_prop)]
  have hL : (fun w => Complex.exp ((θ:ℂ)*(X t w:ℂ)*Complex.I)) =
      fun w => Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) := by
    funext w
    congr 1
    push_cast
    ring
  have hR : (fun w => Complex.exp ((θ:ℂ)*(Y t w:ℂ)*Complex.I)) =
      fun w => Complex.exp (Complex.I * (↑((-θ) * X t w) : ℂ)) := by
    funext w
    congr 1
    simp only [Y]
    push_cast
    ring
  rw [hL,hR,hΨ t θ,hΨ t (-θ),hEven θ]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Ψ : ℝ → ℂ)
    (hX : IsRealLevyProcess P X) (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ) * Ψ θ))
    (α c : ℝ) (hα : α < 2) (hStable : ∀ θ : ℝ, Ψ θ = ((c * |θ| ^ α : ℝ) : ℂ)) :
    ¬ (0 < creepingProbability P X (fun _ => ⊤) 1) ∧
    ¬ (0 < creepingProbability P (fun t w => -X t w) (fun _ => ⊤) 1) := by
  have hEven θ : Ψ (-θ) = Ψ θ := by rw [hStable (-θ),hStable θ,abs_neg]
  have hLaw := evenCharacteristicExponentGivesReflectionPathLawV1 P X hX Ψ hΨ hEven
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hC := realLevyWholePathLawDeterminesCreepingV1 P P X (fun t w => -X t w) hX hY 1 zero_le_one hLaw
  obtain ⟨hHF,hBoth⟩ := Kyprianou.Ch07.exercise7_6_GaussianAndTwoSidedCreeping P X b sigma2 Pi Ψ hX hTriplet hΨ
  have hAbs : Tendsto (fun θ : ℝ => |θ|) atTop atTop := tendsto_atTop_atTop.mpr
      fun a => ⟨a,fun x hx => hx.trans (le_abs_self x)⟩
  have hi : Tendsto (fun θ : ℝ => θ) atTop (comap (fun θ : ℝ => |θ|) atTop) :=
    tendsto_comap_iff.mpr hAbs
  have hHF' := hHF.comp hi
  have hLimR : Tendsto (fun θ : ℝ => c * θ ^ (-(2-α))) atTop (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ => θ ^ (-(2-α))) atTop (𝓝 0) := by
      first
      | exact tendsto_rpow_neg_atTop (sub_pos.mpr hα)
      | exact Real.tendsto_rpow_atTop_nhds_zero_of_neg (neg_lt_zero.mpr (sub_pos.mpr hα))
      | have hn : Tendsto (fun θ : ℝ => (-(2-α)) * Real.log θ) atTop atBot :=
          (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hα))).comp Real.tendsto_log_atTop
        apply (Real.tendsto_exp_atBot.comp hn).congr'
        filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
        rw [Real.rpow_def_of_pos hθ, mul_comm]
    simpa using h.const_mul c
  have hLimC : Tendsto (fun θ : ℝ => ((c * θ ^ (-(2-α)):ℝ):ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hLimR
  have hZero : Tendsto (fun θ : ℝ => Ψ θ/((θ^2:ℝ):ℂ)) atTop (𝓝 0) := by
    apply hLimC.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
    have he : c * θ ^ (-(2-α)) = (c * θ ^ α) / θ^2 := by
      rw [show -(2-α) = α-2 by ring,Real.rpow_sub hθ,mul_div_assoc] <;> norm_num [Real.rpow_two]
    rw [hStable θ,abs_of_pos hθ,he,Complex.ofReal_div]
  have hz := congrArg Complex.re (tendsto_nhds_unique hHF' hZero)
  have hs : sigma2 = 0 := by
    apply NNReal.coe_injective
    change (sigma2:ℝ) = 0
    simp at hz
    linarith
  have hn : ¬ (0 < creepingProbability P X (fun _ => ⊤) 1) := by
    intro h
    have hd : 0 < creepingProbability P (fun t w => -X t w) (fun _ => ⊤) 1 := hC ▸ h
    have ht := hBoth.mp ⟨h,hd⟩
    exact (hs ▸ ht).false
  exact ⟨hn,by simpa only [← hC] using hn⟩
