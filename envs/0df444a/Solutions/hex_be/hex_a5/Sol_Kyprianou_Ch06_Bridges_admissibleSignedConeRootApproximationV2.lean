-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleSignedConeRootApproximationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:21:49.365001+00:00
-- url     : https://prove2.me/submissions/1a4f83bf-b425-4ee4-9db9-c27e2d29ba24

import Theorems.hex_dc.hex_6f.Thm_Kyprianou_Ch06_Bridges_jointCharacteristicRootSumLawV2
import Theorems.hex_dc.hex_e0.Thm_Kyprianou_Ch06_Bridges_jointCharRootLaplaceFourierPowerV2
import Theorems.hex_c6.hex_c7.Thm_Kyprianou_Ch06_Bridges_nonnegativeConvolutionRootSupport
import Theorems.hex_dd.hex_a9.Thm_Kyprianou_Ch06_Bridges_nonpositiveConvolutionRootSupport
import Theorems.hex_93.hex_24.Thm_Kyprianou_Ch06_Bridges_laplaceRootWeightedMassBoundV2
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

private theorem positiveLaplace (nu : Measure (NNReal × Real)) [IsProbabilityMeasure nu]
    (f : NNReal × Real → Real) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    0 < ∫ z, Real.exp (-f z) ∂nu := by
  have hi : Integrable (fun z => Real.exp (-f z)) nu := by
    apply Integrable.of_bound (C := 1)
    · exact (Real.continuous_exp.measurable.comp hf.neg).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 z))
  apply (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) hi).mpr
  have hs : Function.support (fun z => Real.exp (-f z)) = univ := by
    ext z
    simp [Function.mem_support,Real.exp_ne_zero]
  rw [hs,measure_univ]
  norm_num

theorem solution (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (nu : Nat → Measure (NNReal × Real)) (C : Real),
      0 ≤ C ∧ ∀ n : Nat,
      IsProbabilityMeasure (nu n) ∧
      (∀ᵐ z ∂nu n, if positive then 0 ≤ z.2 else z.2 ≤ 0) ∧
      (∀ a b : Complex,
        (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂mu) =
        (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂nu n)^(n+1)) ∧
      (↑(n+1) : Real) * (1 - ∫ z, Real.exp (-(z.1 : Real)) ∂nu n) ≤ C ∧
      (↑(n+1) : Real) * (1 - ∫ z, Real.exp (-|z.2|) ∂nu n) ≤ C := by
  classical
  letI : IsProbabilityMeasure mu := h.1
  have hm : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    have hs : MeasurableSet {z : NNReal × Real | if positive then 0 ≤ z.2 else z.2 ≤ 0} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_le (by fun_prop) (by fun_prop)
    rw [show {z : NNReal × Real | ¬ (if positive then 0 ≤ z.2 else z.2 ≤ 0)} =
      {z | if positive then 0 ≤ z.2 else z.2 ≤ 0}ᶜ from rfl,
      measure_compl hs (measure_ne_top _ _)]
    have hh := h.2.1
    rw [measure_univ,hh,tsub_self]
  choose nu hnu hroot using fun n : Nat => h.2.2.2 (n+1) (Nat.succ_pos n)
  let C : Real := max 0 (max (-Real.log (∫ z, Real.exp (-(z.1 : Real)) ∂mu))
    (-Real.log (∫ z, Real.exp (-|z.2|) ∂mu)))
  refine ⟨nu,C,le_max_left _ _,?_⟩
  intro n
  letI : IsProbabilityMeasure (nu n) := hnu n
  let S (x : Fin (n+1) → NNReal × Real) : NNReal × Real :=
    (∑ i, (x i).1, ∑ i, (x i).2)
  have hS : Measurable S :=
    (Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum _ fun i _ => measurable_snd.comp (measurable_pi_apply i))
  have hsum := Bridges.jointCharacteristicRootSumLawV2 mu (nu n) (n+1) (hroot n)
  have hsign : ∀ᵐ z ∂nu n, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hm ⊢
      apply Bridges.nonpositiveConvolutionRootSupport (n+1) (Nat.succ_pos n) (nu n)
      rw [hsum] at hm
      exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_snd measurable_const)).mp hm
    · simp only [if_true] at hm ⊢
      apply Bridges.nonnegativeConvolutionRootSupport (n+1) (Nat.succ_pos n) (nu n)
      rw [hsum] at hm
      exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_snd)).mp hm
  have hp := Bridges.jointCharRootLaplaceFourierPowerV2 mu (nu n) (n+1) (hroot n)
  have ht : (∫ z, Real.exp (-(z.1 : Real)) ∂nu n)^(n+1) =
      ∫ z, Real.exp (-(z.1 : Real)) ∂mu := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_pow]
    have he (m : Measure (NNReal × Real)) :
        (↑(∫ z, Real.exp (-(z.1 : Real)) ∂m) : Complex) =
          ∫ z, Complex.exp (-(↑(z.1 : Real) : Complex)) ∂m := by
      calc
        _ = ∫ z, (↑(Real.exp (-(z.1 : Real))) : Complex) ∂m :=
          (integral_ofReal (𝕜 := Complex) (μ := m) (f := fun z => Real.exp (-(z.1 : Real)))).symm
        _ = _ := by simp only [Complex.ofReal_exp,Complex.ofReal_neg]
    rw [he (nu n), he mu]
    simpa using (hp (-1) 0).symm
  have hx : (∫ z, Real.exp (-|z.2|) ∂nu n)^(n+1) =
      ∫ z, Real.exp (-|z.2|) ∂mu := by
    have he (m : Measure (NNReal × Real))
        (hm' : ∀ᵐ z ∂m, if positive then 0 ≤ z.2 else z.2 ≤ 0) :
        (↑(∫ z, Real.exp (-|z.2|) ∂m) : Complex) =
          ∫ z, Complex.exp ((if positive then (-1 : Complex) else 1)*(z.2 : Complex)) ∂m := by
      calc
        _ = ∫ z, (↑(Real.exp (-|z.2|)) : Complex) ∂m :=
          (integral_ofReal (𝕜 := Complex) (μ := m) (f := fun z => Real.exp (-|z.2|))).symm
        _ = _ := ?_
      apply integral_congr_ae
      filter_upwards [hm'] with z hz
      cases positive
      · simp only [Bool.false_eq_true,if_false] at hz ⊢
        simp [abs_of_nonpos hz,Complex.ofReal_exp]
      · simp only [if_true] at hz ⊢
        simp [abs_of_nonneg hz,Complex.ofReal_exp]
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_pow,he (nu n) hsign,he mu hm]
    simpa using (hp 0 (if positive then -1 else 1)).symm
  refine ⟨hnu n,hsign,hp,?_,?_⟩
  · exact (Bridges.laplaceRootWeightedMassBoundV2 _ _ (n+1)
      (positiveLaplace (nu n) (fun z => (z.1 : Real)) (by fun_prop) (fun z => z.1.2)) ht).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Bridges.laplaceRootWeightedMassBoundV2 _ _ (n+1)
      (positiveLaplace (nu n) (fun z => |z.2|) (by fun_prop) (fun z => abs_nonneg _)) hx).trans
      ((le_max_right _ _).trans (le_max_right _ _))
