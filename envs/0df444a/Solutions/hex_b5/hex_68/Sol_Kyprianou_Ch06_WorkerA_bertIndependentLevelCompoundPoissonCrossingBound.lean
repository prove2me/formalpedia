-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertIndependentLevelCompoundPoissonCrossingBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:53:29.50478+00:00
-- url     : https://prove2.me/submissions/84c90ddc-774f-4760-8469-43f6122ef704

import Theorems.hex_70.hex_a1.Thm_Kyprianou_Ch03_momentCPCharPowV1
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.ENNReal.BigOperators
import Theorems.hex_36.hex_9e.Thm_Kyprianou_Ch06_WorkerA_bertFixedCountCrossingBound
import Theorems.hex_78.hex_65.Thm_Kyprianou_Ch06_WorkerA_bertPoissonAverageCrossingBound
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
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

/-- A positive compound Poisson sum crosses a fixed level only with the distinguished-mark bound. -/
theorem local_cp_crossing (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 < x) (r : NNReal) (y : Real) (hy : 0 ≤ y) :
    KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F) (Ioi y) ≤
      (r : ENNReal) * ∫⁻ x,
        ENNReal.ofReal (Real.exp (1-y/x)) *
        ENNReal.ofReal (Real.exp ((r : Real) *
          ((∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal - 1))) ∂F := by
  let a (n : Nat) := ∫⁻ z : Fin n → Real,
    if y < ∑ i, z i then (1 : ENNReal) else 0
    ∂Measure.pi (fun _ => F)
  let H (x : Real) := ENNReal.ofReal (Real.exp (1-y/x))
  let g (x u : Real) := ENNReal.ofReal (Real.exp (min x u / x))
  let m (x : Real) := (∫⁻ u, g x u ∂F).toReal
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hg : Measurable (Function.uncurry g) := by dsimp [g,Function.uncurry]; fun_prop
  have hm : Measurable m := hg.lintegral_prod_right.ennreal_toReal
  have hfin (x : Real) : (∫⁻ u, g x u ∂F) ≠ ⊤ := by
    have hb : (∫⁻ u, g x u ∂F) ≤ ENNReal.ofReal (Real.exp 1) := by
      calc
        _ ≤ ∫⁻ _u, ENNReal.ofReal (Real.exp 1) ∂F := by
          apply lintegral_mono_ae
          filter_upwards [hF] with u hu
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          rcases lt_trichotomy x 0 with hx|hx|hx
          · rw [min_eq_left (hx.le.trans hu.le),div_self (ne_of_lt hx)]
          · simp [hx]
          · exact (div_le_iff₀ hx).2 (by simpa using min_le_left x u)
        _ = _ := by simp
    exact ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top)
  have hm0 (x : Real) : 0 ≤ m x := ENNReal.toReal_nonneg
  have ha : a 0 = 0 := by simp [a,not_lt_of_ge hy]
  have hcount (n : Nat) : a (n+1) ≤ ((n+1 : Nat) : ENNReal) *
      ∫⁻ x, H x * (ENNReal.ofReal (m x))^n ∂F := by
    have h := Kyprianou.Ch06.WorkerA.bertFixedCountCrossingBound F hF n y hy
    simpa only [a,H,m,g,ENNReal.ofReal_toReal (hfin _)] using h
  have hbound := Kyprianou.Ch06.WorkerA.bertPoissonAverageCrossingBound
    F r a H m hH hm hm0 ha hcount
  rw [local_cp_mixture,Measure.sum_apply _ measurableSet_Ioi]
  simp only [Measure.smul_apply,smul_eq_mul]
  have he (n : Nat) : ((Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i))
      (Ioi y) = a n := by
    let S (z : Fin n → Real) := ∑ i, z i
    have hS : Measurable S := by dsimp [S]; fun_prop
    rw [Measure.map_apply hS measurableSet_Ioi]
    have hh : (fun z : Fin n → Real => if y < S z then (1 : ENNReal) else 0) =
        (S ⁻¹' Ioi y).indicator (fun _ => 1) := by
      funext z
      rfl
    change _ = ∫⁻ z, (if y < S z then (1 : ENNReal) else 0) ∂Measure.pi (fun _ => F)
    rw [hh,lintegral_indicator_const (hS measurableSet_Ioi),one_mul]
  simp_rw [he]
  exact hbound

/-- A positive compound Poisson sum compared with an independent nonnegative level. -/
theorem solution (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 < x) (hG : ∀ᵐ y ∂G, 0 ≤ y) (r : NNReal) :
    ((KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)).prod G)
      {p : Real × Real | p.2 < p.1} ≤
      (r : ENNReal) * ∫⁻ x,
        ENNReal.ofReal (Real.exp 1) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (-y/x)) ∂G) *
        ENNReal.ofReal (Real.exp ((r : Real) *
          ((∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal - 1))) ∂F := by
  let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
  let m (x : Real) := (∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal
  let K (x : Real) := ENNReal.ofReal (Real.exp ((r : Real) * (m x-1)))
  have hm : Measurable m := by
    apply Measurable.ennreal_toReal
    apply Measurable.lintegral_prod_right
    fun_prop
  have hK : Measurable K := by dsimp [K]; fun_prop
  let I (y x : Real) := ENNReal.ofReal (Real.exp (1-y/x)) * K x
  have hI : Measurable (Function.uncurry I) := by
    change Measurable (fun p : Real × Real => ENNReal.ofReal (Real.exp (1-p.1/p.2)) * K p.2)
    exact (by fun_prop : Measurable (fun p : Real × Real => ENNReal.ofReal (Real.exp (1-p.1/p.2)))).mul (hK.comp measurable_snd)
  have hIm : Measurable (fun y => ∫⁻ x, I y x ∂F) := hI.lintegral_prod_right
  have hset : MeasurableSet {p : Real × Real | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  letI : IsFiniteMeasure ((r : ENNReal) • F) := ⟨by simp [Measure.smul_apply]⟩
  have hCfinite : IsProbabilityMeasure C := by
    exact ⟨KSATSingleFlip.Connect.compound_poisson_probability _⟩
  letI := hCfinite
  have hmeasure : C.prod G {p : Real × Real | p.2 < p.1} =
      ∫⁻ y, C (Ioi y) ∂G := by
    have h := lintegral_indicator_const (μ := C.prod G) hset (1 : ENNReal)
    rw [one_mul] at h
    rw [← h]
    rw [lintegral_prod_symm _ ((measurable_const.indicator hset).aemeasurable)]
    apply lintegral_congr
    intro y
    have he : (fun x : Real => {p : Real × Real | p.2 < p.1}.indicator
        (fun _ => (1 : ENNReal)) (x,y)) = (Ioi y).indicator (fun _ => 1) := by
      funext x
      rfl
    rw [he,lintegral_indicator_const measurableSet_Ioi,one_mul]
  rw [hmeasure]
  calc
    _ ≤ ∫⁻ y, (r : ENNReal) * (∫⁻ x, I y x ∂F) ∂G := by
      apply lintegral_mono_ae
      filter_upwards [hG] with y hy
      exact local_cp_crossing F hF r y hy
    _ = _ := by
      rw [lintegral_const_mul _ hIm,lintegral_lintegral_swap hI.aemeasurable]
      congr 1
      apply lintegral_congr
      intro x
      have hE (y : Real) : I y x =
          ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-y/x)) * K x := by
        dsimp [I]
        rw [show 1-y/x = 1+(-y/x) by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hE]
      have hM : Measurable (fun y : Real => ENNReal.ofReal (Real.exp (-y/x))) := by fun_prop
      have hMM : Measurable (fun y : Real => ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-y/x))) := measurable_const.mul hM
      rw [lintegral_mul_const _ hMM,lintegral_const_mul _ hM]
