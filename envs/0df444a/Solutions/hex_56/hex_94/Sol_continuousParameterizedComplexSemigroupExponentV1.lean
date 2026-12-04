-- Prove2me | solution 1 for continuousParameterizedComplexSemigroupExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:51:13.299675+00:00
-- url     : https://prove2.me/submissions/30e1c94b-9066-4b0d-a4a9-9bde8f9030a8

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

private theorem continuousComplexSemigroupExponentialV1
    (g : ℝ → ℂ) (hg : Continuous g) (h0 : g 0 = 1)
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → g (s+t) = g s * g t) :
    ∃ z : ℂ, (∀ t : ℝ, 0 ≤ t → g t = Complex.exp (-(↑t:ℂ) * z)) ∧
      (∀ T : ℝ, 0 < T → (∫ t in 0..T, g t) ≠ 0 →
        z = (1 - g T) / (∫ t in 0..T, g t)) := by
  let H (t : ℝ) := ∫ s in 0..t, g s
  have hHd (t : ℝ) : HasDerivAt H (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) (hg.continuousAt)
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hT : ∃ T : ℝ, 0 < T ∧ H T ≠ 0 := by
    by_contra! hh
    have hZ : EqOn H (fun _ => (0:ℂ)) (Ici (0:ℝ)) := by
      intro t ht
      rcases (show 0 ≤ t from ht).eq_or_lt with he | hp
      · rw [← he,hH0]
      · exact hh t hp
    have hD : HasDerivWithinAt H 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℂ)).congr hZ hH0
    have hu := uniqueDiffWithinAt_Ici (0:ℝ)
    have hv := ((hHd 0).hasDerivWithinAt (s := Ici 0)).derivWithin hu
    rw [hD.derivWithin hu, h0] at hv
    exact zero_ne_one hv
  have hFund (t T : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) : H (t+T)-H t = g t*H T := by
    have hTrans : (∫ s in 0..T, g (s+t)) = ∫ s in t..t+T, g s := by
      simpa only [zero_add,add_comm T t] using (intervalIntegral.integral_comp_add_right
        (f := g) (a := 0) (b := T) t)
    have hAdd : H t + (∫ s in t..t+T, g s) = H (t+T) :=
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    calc
      H (t+T)-H t = (∫ s in t..t+T, g s) := by rw [← hAdd, add_sub_cancel_left]
      _ = ∫ s in 0..T, g (s+t) := hTrans.symm
      _ = ∫ s in 0..T, g t * g s := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs0 : 0 ≤ s := (show s ∈ Icc (0:ℝ) T from by simpa [uIcc_of_le hT] using hs).1
        change g (s+t) = g t * g s
        rw [add_comm s t,hm t s ht hs0]
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hDer (T : ℝ) (hT : 0 < T) (hNe : H T ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt g (-((1-g T)/H T) * g t) (Ici t) t := by
    let K (s : ℝ) := (H (s+T)-H s) / H T
    have hK : HasDerivAt K ((g (t+T)-g t)/H T) t := by
      have hShift : HasDerivAt (fun s => H (s+T)) (g (t+T)) t := by
        have hi : HasDerivAt (fun s : ℝ => s+T) 1 t := by
          simpa only [id_eq] using (hasDerivAt_id t).add_const T
        simpa only [Function.comp_def,one_smul] using (hHd (t+T)).scomp t hi
      exact (hShift.sub (hHd t)).div_const _
    have hEq (s : ℝ) (hs : s ∈ Ici t) : g s = K s := by
      dsimp only [K]
      rw [hFund s T (ht.trans hs) hT.le]
      exact (mul_div_cancel_right₀ _ hNe).symm
    have hD := hK.hasDerivWithinAt.congr hEq (hEq t (mem_Ici.mpr le_rfl))
    have hCoeff : (g (t+T)-g t)/H T = -((1-g T)/H T) * g t := by
      rw [hm t T ht hT.le]
      ring
    rwa [hCoeff] at hD
  obtain ⟨T,hTp,hTn⟩ := hT
  let z := (1 - g T)/H T
  have hExp (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp ((↑s:ℂ)*z))
      (Complex.exp ((↑t:ℂ)*z)*z) t := by
    apply HasDerivAt.cexp
    simpa using ((hasDerivAt_id (t:ℂ)).mul_const z).comp_ofReal
  let J (t : ℝ) := g t * Complex.exp ((↑t:ℂ)*z)
  have hJ : Continuous J := hg.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hJd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt J 0 (Ici t) t := by
    have hx := (hDer T hTp hTn t ht).mul (hExp t).hasDerivWithinAt
    convert hx using 1 <;> try rfl
    change 0 = (-z*g t)*Complex.exp ((↑t:ℂ)*z) +
      g t*(Complex.exp ((↑t:ℂ)*z)*z)
    ring
  have hJeq (t : ℝ) (ht : 0 ≤ t) : J t = 1 := by
    calc
      J t = J 0 := constant_of_has_deriv_right_zero hJ.continuousOn
        (fun y hy => hJd y hy.1) t ⟨ht,le_rfl⟩
      _ = 1 := by simp [J,h0]
  refine ⟨z, fun t ht => ?_,?_⟩
  · have he := (eq_div_iff (Complex.exp_ne_zero ((↑t:ℂ)*z))).mpr (hJeq t ht)
    simpa only [one_div,← Complex.exp_neg,neg_mul] using he
  · intro R hR hNE
    have hu := uniqueDiffWithinAt_Ici (0:ℝ)
    have hEq := ((hDer T hTp hTn 0 le_rfl).derivWithin hu).symm.trans
      ((hDer R hR hNE 0 le_rfl).derivWithin hu)
    have hh : -z = -((1-g R)/H R) := by simpa [h0,z] using hEq
    exact neg_inj.mp hh

theorem solution
    {A : Type} [TopologicalSpace A] (g : A → ℝ → ℂ)
    (hg : ∀ a, Continuous (g a)) (h0 : ∀ a, g a 0 = 1)
    (hm : ∀ a s t, 0 ≤ s → 0 ≤ t → g a (s+t) = g a s * g a t)
    (hpar : ∀ T, 0 < T → Continuous (fun a => g a T))
    (hint : ∀ T, 0 < T → Continuous (fun a => ∫ t in 0..T, g a t)) :
    ∃ k : A → ℂ, Continuous k ∧
      (∀ a t, 0 ≤ t → g a t = Complex.exp (-(↑t:ℂ) * k a)) ∧
      (∀ a T, 0 < T → (∫ t in 0..T, g a t) ≠ 0 →
        k a = (1 - g a T) / (∫ t in 0..T, g a t)) := by
  choose k he hk using
    (fun a => continuousComplexSemigroupExponentialV1 (g a) (hg a) (h0 a) (hm a))
  refine ⟨k, continuous_iff_continuousAt.mpr (fun a => ?_), he, hk⟩
  obtain ⟨T,hT,hNe⟩ : ∃ T : ℝ, 0 < T ∧ (∫ t in 0..T, g a t) ≠ 0 := by
    let H (t : ℝ) := ∫ s in 0..t, g a s
    have hHd : HasDerivAt H (1 : ℂ) 0 := by
      rw [← h0 a]
      exact intervalIntegral.integral_hasDerivAt_right ((hg a).intervalIntegrable 0 0)
        ((hg a).stronglyMeasurableAtFilter _ _) (hg a).continuousAt
    by_contra! hh
    have hZ : EqOn H (fun _ => (0:ℂ)) (Ici (0:ℝ)) := by
      intro t ht
      rcases (show 0 ≤ t from ht).eq_or_lt with heq | hp
      · rw [← heq]; exact intervalIntegral.integral_same
      · exact hh t hp
    have hZero : HasDerivWithinAt H 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℂ)).congr hZ intervalIntegral.integral_same
    have hu := uniqueDiffWithinAt_Ici (0:ℝ)
    have hh := (hHd.hasDerivWithinAt (s := Ici 0)).derivWithin hu
    rw [hZero.derivWithin hu] at hh
    exact zero_ne_one hh
  have hDen : ∀ᶠ b in 𝓝 a, (∫ t in 0..T, g b t) ≠ 0 :=
    (hint T hT).continuousAt.eventually_ne hNe
  have hEv : k =ᶠ[𝓝 a] fun b => (1 - g b T) / (∫ t in 0..T, g b t) :=
    hDen.mono (fun b hn => hk b T hT hn)
  apply ContinuousAt.congr _ hEv.symm
  exact ((continuous_const.sub (hpar T hT)).continuousAt).div (hint T hT).continuousAt hNe
