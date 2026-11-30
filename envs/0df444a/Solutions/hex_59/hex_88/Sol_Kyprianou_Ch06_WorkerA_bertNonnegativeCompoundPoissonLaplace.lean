-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertNonnegativeCompoundPoissonLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:46:05.043241+00:00
-- url     : https://prove2.me/submissions/b847092e-488f-4f41-9f96-068916c6503a

import Theorems.hex_70.hex_a1.Thm_Kyprianou_Ch03_momentCPCharPowV1
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.ENNReal.BigOperators
import Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- The convolution powers of a probability measure have the iid finite-sum law. -/
theorem bert_convPow_product (F : Measure Real) [IsProbabilityMeasure F] (n : Nat) :
    KSATSingleFlip.Connect.convPow F n =
      (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i) := by
  have hf (k : Nat) : IsFiniteMeasure (KSATSingleFlip.Connect.convPow F k) := by
    induction k with
    | zero => simp [KSATSingleFlip.Connect.convPow]; infer_instance
    | succ k ih =>
      letI := ih
      change IsFiniteMeasure (F.conv (KSATSingleFlip.Connect.convPow F k))
      infer_instance
  letI := hf n
  apply Measure.ext_of_charFun
  funext q
  rw [Kyprianou.Ch03.momentCPCharPowV1, charFun_map_sum_pi_eq_prod]
  simp

/-- Scaling the intensity scales its convolution powers by the corresponding power. -/
theorem bert_convPow_smul (F : Measure Real) [IsProbabilityMeasure F] (r : NNReal)
    (n : Nat) : KSATSingleFlip.Connect.convPow ((r : ENNReal) • F) n =
      (r : ENNReal)^n • KSATSingleFlip.Connect.convPow F n := by
  have hprob (k : Nat) : IsProbabilityMeasure (KSATSingleFlip.Connect.convPow F k) := by
    rw [bert_convPow_product F k]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  induction n with
  | zero => simp [KSATSingleFlip.Connect.convPow]
  | succ n ih =>
    letI := hprob n
    change ((r : ENNReal) • F).conv
      (KSATSingleFlip.Connect.convPow ((r : ENNReal) • F) n) =
      (r : ENNReal)^(n+1) • F.conv (KSATSingleFlip.Connect.convPow F n)
    rw [ih, Measure.conv_smul_right, Measure.conv_smul_left, smul_smul,pow_succ]

/-- The finite compound Poisson distribution is a Poisson mixture of iid mark sums. -/
theorem local_cp_mixture (F : Measure Real) [IsProbabilityMeasure F] (r : NNReal) :
    KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F) =
      Measure.sum (fun n : Nat => poissonMeasure r {n} •
        (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i)) := by
  have hu : ((r : ENNReal) • F) univ = (r : ENNReal) := by
    simp [Measure.smul_apply]
  unfold KSATSingleFlip.Connect.compoundPoisson
  rw [if_neg (by rw [hu]; exact ENNReal.coe_ne_top),hu]
  congr 1
  funext n
  rw [bert_convPow_smul F r n,smul_smul,bert_convPow_product F n,
    poissonMeasure_singleton,ENNReal.coe_toReal]
  congr 1
  have hr : (r : ENNReal) = ENNReal.ofReal (r : Real) := ENNReal.ofReal_coe_nnreal.symm
  rw [hr,← ENNReal.ofReal_pow r.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Nonnegative compound Poisson sums have the exact Laplace transform. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (s : Real) (hs : 0 ≤ s) :
    let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
    (∀ᵐ y ∂C, 0 ≤ y) ∧
    (∫⁻ y, ENNReal.ofReal (Real.exp (-s*y)) ∂C) =
      ENNReal.ofReal (Real.exp ((r : Real) *
        ((∫⁻ x, ENNReal.ofReal (Real.exp (-s*x)) ∂F).toReal - 1))) := by
  let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
  let g (x : Real) := ENNReal.ofReal (Real.exp (-s*x))
  let m := (∫⁻ x, g x ∂F).toReal
  let L (n : Nat) := (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i)
  have hmix : C = Measure.sum (fun n : Nat => poissonMeasure r {n} • L n) :=
    local_cp_mixture F r
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hp (n : Nat) : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => F), ∀ i : Fin n, 0 ≤ z i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => F) i).quasiMeasurePreserving.ae hF
  have hnonneg (n : Nat) : L n (Iio 0) = 0 := by
    rw [show L n = (Measure.pi (fun _ : Fin n => F)).map
      (fun z => ∑ i, z i) from rfl, Measure.map_apply (by fun_prop) measurableSet_Iio]
    apply measure_mono_null (t := {z : Fin n → Real | ¬ ∀ i, 0 ≤ z i}) _ (ae_iff.mp (hp n))
    intro z hz h
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => h i)) hz
  have hC : ∀ᵐ y ∂C, 0 ≤ y := by
    rw [ae_iff]
    change C {y : Real | ¬ 0 ≤ y} = 0
    rw [show {y : Real | ¬ 0 ≤ y} = Iio 0 from by ext y; simp [not_le],
      hmix,Measure.sum_apply _ measurableSet_Iio]
    simp [Measure.smul_apply,hnonneg]
  have hfin : (∫⁻ x, g x ∂F) ≠ ⊤ := by
    have hb : (∫⁻ x, g x ∂F) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _x, (1 : ENNReal) ∂F := by
          apply lintegral_mono_ae
          filter_upwards [hF] with x hx
          change ENNReal.ofReal (Real.exp (-s*x)) ≤ 1
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
        _ = 1 := by simp
    exact ne_of_lt (hb.trans_lt ENNReal.one_lt_top)
  have hprod (n : Nat) : (∫⁻ y, g y ∂L n) = (ENNReal.ofReal m)^n := by
    rw [show L n = (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i) from rfl,
      lintegral_map hg (by fun_prop)]
    have he (z : Fin n → Real) : g (∑ i, z i) = ∏ i, g (z i) := by
      dsimp [g]
      rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => (Real.exp_pos _).le)]
    simp_rw [he]
    have hi : iIndepFun (fun i : Fin n => fun z : Fin n → Real => g (z i))
        (Measure.pi (fun _ => F)) := iIndepFun_pi (fun _ => hg.aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
      (fun i => hg.comp (measurable_pi_apply i))]
    have ht (i : Fin n) : (∫⁻ z : Fin n → Real, g (z i) ∂Measure.pi (fun _ => F)) =
        ∫⁻ x, g x ∂F :=
      (measurePreserving_eval (fun _ : Fin n => F) i).lintegral_comp hg
    simp_rw [ht]
    simp [m,ENNReal.ofReal_toReal hfin]
  change (∀ᵐ y ∂C, 0 ≤ y) ∧ (∫⁻ y, g y ∂C) = _
  refine ⟨hC,?_⟩
  rw [hmix,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,hprod]
  exact Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries r m ENNReal.toReal_nonneg
