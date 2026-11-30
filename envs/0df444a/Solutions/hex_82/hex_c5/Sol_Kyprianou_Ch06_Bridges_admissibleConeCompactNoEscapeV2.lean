-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleConeCompactNoEscapeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:39:50.404988+00:00
-- url     : https://prove2.me/submissions/dcebc0b7-f69c-4d87-995a-b6b9b24a802a

import Theorems.hex_86.hex_89.Thm_Kyprianou_Ch06_Bridges_continuousComplexPowerDividedDifferenceV2
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private abbrev U := Set.Icc (0 : Real) 1
private abbrev K := U × U × U

private theorem realKernel (s : Real) (hs : 0 < s) :
    ∃ P G : C(U,Complex),
      (∀ x, P x = (↑((x : Real)^s) : Complex)) ∧
      (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) ∧
      (∀ x, (G x).re ≤ 0) ∧
      (∀ (x : U) (t : Real), 0 ≤ t → (x : Real) = Real.exp (-t) →
        P x = Complex.exp (-(s : Complex)*(t : Complex))) := by
  obtain ⟨P,G,hP,hG,hG1,hExp⟩ :=
    Bridges.continuousComplexPowerDividedDifferenceV2 (s : Complex) (by simpa using hs)
  have hreal (x : U) : P x = (↑((x : Real)^s) : Complex) := by
    rw [hP,Complex.ofReal_cpow x.2.1]
  refine ⟨P,G,hreal,hG,?_,hExp⟩
  intro x
  by_cases hx : (x : Real) = 1
  · have he : x = (⟨1,by norm_num⟩ : U) := Subtype.ext hx
    rw [he,hG1]
    simpa using hs.le
  · have h := congrArg Complex.re (hG x)
    rw [hreal] at h
    simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero] at h
    have hle := Real.rpow_le_one x.2.1 x.2.2 hs.le
    have hpos : 0 < 1-(x : Real) := sub_pos.mpr (lt_of_le_of_ne x.2.2 hx)
    by_contra! hn
    nlinarith [mul_pos hpos hn]

theorem solution (mu : Measure (NNReal × Real)) [IsProbabilityMeasure mu]
    (lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
    (hgraph : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real))
    (htransform : ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)))) :
    (lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
      {q | (q.1 : Real) = 0 ∨ (q.2.1 : Real) = 0} = 0 := by
  classical
  let L : Measure K := lam
  let A : Set K := {q | (q.1 : Real) = 0 ∨ (q.2.1 : Real) = 0}
  have hA : MeasurableSet A := by
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  let c := L.real A
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hBound (s : Real) (hs : 0 < s) :
      ‖∫ z, Complex.exp (-(s : Complex)*(↑(z.1 : Real) : Complex)-
          (s : Complex)*(↑(|z.2| : Real) : Complex)) ∂mu‖ ≤ Real.exp (-c/2) := by
    obtain ⟨P,G,hP,hG,hGneg,hExp⟩ := realKernel s hs
    let F : C(K,Complex) := ⟨fun q => (↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1,by fun_prop⟩
    have hf := (BoundedContinuousFunction.mkOfCompact F).integrable L
    have hFneg (q : K) : (F q).re ≤ 0 := by
      change ((↑(q.2.2 : Real) : Complex)*G q.1 +
        (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1).re ≤ 0
      rw [hP]
      simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos q.2.2.2.1 (hGneg _))
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr q.2.2.2.2)
          (Real.rpow_nonneg q.1.2.1 _)) (hGneg _))
    have hEdge : ∀ᵐ q ∂L, q ∈ A → (F q).re ≤ -1/2 := by
      filter_upwards [hgraph] with q hq hqa
      let D := 2-(q.1 : Real)-(q.2.1 : Real)
      have hD0 : 0 ≤ D := by dsimp [D]; linarith [q.1.2.2,q.2.1.2.2]
      have hD2 : D ≤ 2 := by dsimp [D]; linarith [q.1.2.1,q.2.1.2.1]
      have hq' : (1-(q.2.2 : Real))*D = 1-(q.2.1 : Real) := by dsimp [D] at *; nlinarith only [hq]
      have ht := congrArg Complex.ofReal hq
      have hx := congrArg Complex.ofReal hq'
      push_cast at ht hx
      have he : (↑D : Complex)*F q = P q.1*P q.2.1-1 := by
        change (↑D : Complex)*((↑(q.2.2 : Real) : Complex)*G q.1 +
          (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1) = _
        calc
          _ = (↑(1-(q.1 : Real)) : Complex)*G q.1 +
            P q.1*((↑(1-(q.2.1 : Real)) : Complex)*G q.2.1) := by
              dsimp [D] at ht hx ⊢; push_cast at ht hx ⊢; linear_combination G q.1*ht + P q.1*G q.2.1*hx
          _ = _ := by rw [← hG,← hG]; ring
      have hz : P q.1*P q.2.1 = 0 := by
        rcases hqa with hq0 | hq0
        · rw [hP,hq0,Real.zero_rpow hs.ne']; simp
        · rw [hP q.2.1,hq0,Real.zero_rpow hs.ne']; simp
      rw [hz,zero_sub] at he
      have hr := congrArg Complex.re he
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.neg_re,Complex.one_re] at hr
      have hneg := hFneg q
      by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hD2) (neg_nonneg.mpr hneg),mul_nonneg hD0 (show 0 ≤ (F q).re+1/2 by linarith)]
    have hle : (∫ q, (F q).re ∂L) ≤ -c/2 := by
      let f : K → Real := A.indicator (fun _ => -1/2)
      have hi : Integrable f L := (integrable_const _).indicator hA
      have hh : ∀ᵐ q ∂L, (F q).re ≤ f q := by
        filter_upwards [hEdge] with q hq
        by_cases hqA : q ∈ A
        · simpa [f,hqA] using hq hqA
        · simpa [f,hqA] using hFneg q
      calc
        _ ≤ ∫ q, f q ∂L := integral_mono_ae hf.re hi hh
        _ = _ := by rw [show f = A.indicator (fun _ => -1/2) from rfl,integral_indicator hA,setIntegral_const,smul_eq_mul]; dsimp [c]; ring
    rw [htransform (s : Complex) (s : Complex) P P G G hG hG hExp hExp,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    change (∫ q, F q ∂L).re ≤ _
    have hr : (∫ q, (F q).re ∂L) = (∫ q, F q ∂L).re := integral_re hf
    rwa [← hr]
  let s (n : Nat) := (↑(n+1 : Nat) : Real)⁻¹
  have hs (n : Nat) : 0 < s n := by dsimp [s]; positivity
  have hslim : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := Real)).comp (tendsto_add_atTop_nat 1))
  let f (n : Nat) (z : NNReal × Real) := Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
    (s n : Complex)*(↑(|z.2| : Real) : Complex))
  have hlim : Tendsto (fun n => ∫ z, f n z ∂mu) atTop (𝓝 1) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := mu) (F := f)
      (f := fun _ => (1:Complex)) (fun _ => (1:Real))
      (fun n => (show Measurable (f n) by dsimp [f]; fun_prop).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun z => by
        dsimp [f]
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
          Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
        exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs n).le) z.1.2) (mul_nonneg (hs n).le (abs_nonneg z.2))))
      (Eventually.of_forall fun z => by
        have hsc : Tendsto (fun n => (s n : Complex)) atTop (𝓝 0) := by
          have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hslim
          simpa [Function.comp_def] using hh
        have h := Complex.continuous_exp.continuousAt.tendsto.comp
          ((hsc.neg.mul_const (↑(z.1 : Real) : Complex)).sub (hsc.mul_const (↑(|z.2| : Real) : Complex)))
        simpa [f,Function.comp_def] using h)
    simpa using hh
  have hn := (continuous_norm.continuousAt.tendsto.comp hlim)
  have hlim' : Tendsto (fun n => ‖∫ z, f n z ∂mu‖) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hn
  have hle : (1:Real) ≤ Real.exp (-c/2) := le_of_tendsto hlim'
    (Eventually.of_forall fun n => hBound (s n) (hs n))
  have hc0 : c = 0 := by
    have hh := Real.one_le_exp_iff.mp hle
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top L A)).mp hc0
