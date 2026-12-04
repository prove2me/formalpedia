-- Prove2me | solution 1 for bivariateLaplaceSubprobabilitySemigroupExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:59:11.56376+00:00
-- url     : https://prove2.me/submissions/6d17f0d4-da52-4f8b-953c-23af7594bbdf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology NNReal Interval ENNReal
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

private theorem continuousParameterizedComplexSemigroupExponentV1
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

private theorem finiteMeasureBivariateComplexLaplaceContinuousV1
    (μ : Measure (NNReal × NNReal)) [IsFiniteMeasure μ] :
    ContinuousOn
      (fun p : ℂ × ℂ => ∫ y, Complex.exp (-(p.1 * (↑(y.1:ℝ):ℂ) +
        p.2 * (↑(y.2:ℝ):ℂ))) ∂μ)
      {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} := by
  apply MeasureTheory.continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · intro p hp
    fun_prop
  · intro p hp
    filter_upwards [] with y
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    change 0 ≤ p.1.re ∧ 0 ≤ p.2.re at hp
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,neg_nonpos]
    exact add_nonneg (mul_nonneg hp.1 y.1.2) (mul_nonneg hp.2 y.2.2)
  · exact integrable_const _
  · filter_upwards [] with y
    exact (show Continuous (fun p : ℂ × ℂ => Complex.exp
      (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ)))) from by fun_prop).continuousOn

private theorem continuousIntegralOfBoundedParameterizedTransformsV1
    {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    (g : A → ℝ → ℂ) (hg : ∀ a, Continuous (g a))
    (hpar : ∀ t, 0 < t → Continuous (fun a => g a t))
    (hbound : ∀ a t, 0 < t → ‖g a t‖ ≤ 1)
    (T : ℝ) (hT : 0 < T) :
    Continuous (fun a => ∫ t in 0..T, g a t) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => (1:ℝ))
  · intro a
    exact (hg a).aestronglyMeasurable
  · intro a
    filter_upwards [] with t ht
    exact hbound a t (uIoc_of_le hT.le ▸ ht).1
  · exact intervalIntegrable_const
  · filter_upwards [] with t ht
    exact hpar t (uIoc_of_le hT.le ▸ ht).1

private theorem differentiableExponentFromSmallTimeTransformV1
    (k : ℂ → ℂ) (g : ℝ → ℂ → ℂ) (a : ℂ)
    (hk : ContinuousAt k a)
    (hg : ∀ t : ℝ, 0 < t → DifferentiableAt ℂ (g t) a)
    (he : ∀ t : ℝ, 0 < t → ∀ᶠ b in 𝓝 a, g t b = Complex.exp (-(↑t:ℂ) * k b)) :
    DifferentiableAt ℂ k a := by
  let t : ℝ := (Real.pi / 2) / (1 + |(k a).im|)
  have hP : 0 < Real.pi / 2 := by positivity
  have hD : 0 < 1 + |(k a).im| := by positivity
  have ht : 0 < t := div_pos hP hD
  let f (b : ℂ) := -(↑t:ℂ) * k b
  have hfIm (b : ℂ) : (f b).im = -t * (k b).im := by simp [f,Complex.mul_im]
  have hSmall : |(f a).im| < Real.pi / 2 := by
    rw [hfIm,abs_mul,abs_neg,abs_of_pos ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hD]
    nlinarith
  have hStrip : (f a).im ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := abs_lt.mp hSmall
  have hExpRe : 0 < (Complex.exp (f a)).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hStrip)
  have ha : g t a = Complex.exp (f a) := (he t ht).self_of_nhds
  have hs : g t a ∈ Complex.slitPlane := by
    rw [ha]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hExpRe)
  have hf : ContinuousAt f a := continuousAt_const.mul hk
  have hEv : ∀ᶠ b in 𝓝 a, (f b).im ∈ Ioo (-Real.pi) Real.pi := by
    apply ((Complex.continuous_im.continuousAt).comp hf).eventually
    have hlo : -(Real.pi/2) < (f a).im := hStrip.1
    have hhi : (f a).im < Real.pi/2 := hStrip.2
    have hh : (f a).im ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith⟩
    exact isOpen_Ioo.mem_nhds hh
  have htc : (-(↑t:ℂ)) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr ht.ne')
  have hLog : DifferentiableAt ℂ (fun b => Complex.log (g t b) / (-(↑t:ℂ))) a :=
    ((Complex.differentiableAt_log hs).comp a (hg t ht)).div_const _
  apply hLog.congr_of_eventuallyEq
  filter_upwards [he t ht,hEv] with b hb hs
  rw [hb,Complex.log_exp hs.1 hs.2.le]
  change k b = (-(↑t:ℂ) * k b) / (-(↑t:ℂ))
  exact ((eq_div_iff htc).mpr (mul_comm _ _))

private theorem finiteMeasureBoundedWeightedComplexLaplaceDifferentiableV1
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (w : Ω → ℂ)
    (hYm : AEMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hwm : AEMeasurable w μ) (hw : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ 1)
    (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun b => ∫ ω, w ω * Complex.exp (-b * (↑(Y ω):ℂ)) ∂μ) z := by
  let d : ℝ := z.re / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let F (b : ℂ) (ω : Ω) := w ω * Complex.exp (-b * (↑(Y ω):ℂ))
  let D (b : ℂ) (ω : Ω) := F b ω * (-(↑(Y ω):ℂ))
  have hFm (b : ℂ) : AEStronglyMeasurable (F b) μ := by
    apply AEMeasurable.aestronglyMeasurable
    dsimp [F]
    fun_prop
  have hDm (b : ℂ) : AEStronglyMeasurable (D b) μ := by
    apply AEMeasurable.aestronglyMeasurable
    dsimp [D,F]
    fun_prop
  have hFNorm (b : ℂ) (hb : 0 ≤ b.re) (ω : Ω) (hyo : 0 ≤ Y ω) (hwo : ‖w ω‖ ≤ 1) :
      ‖F b ω‖ ≤ Real.exp (-(b.re * Y ω)) := by
    dsimp only [F]
    rw [norm_mul,Complex.norm_exp]
    simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hwo
  have hFin : Integrable (F z) μ := by
    apply (integrable_const (1:ℝ)).mono' (hFm z)
    filter_upwards [hY, hw] with ω hy hw
    exact (hFNorm z hz.le ω hy hw).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz.le hy)))
  have hNs : {b : ℂ | d < b.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [d]; linarith)
  have hBound : ∀ᵐ ω ∂μ, ∀ b ∈ {b : ℂ | d < b.re}, ‖D b ω‖ ≤ d⁻¹ := by
    filter_upwards [hY, hw] with ω hyo hwo
    intro b hb
    change d < b.re at hb
    have hbr : 0 ≤ b.re := hd.le.trans hb.le
    have hE : Real.exp (-(b.re * Y ω)) ≤ Real.exp (-(d * Y ω)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb.le hyo))
    dsimp only [D]
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hyo]
    calc
      ‖F b ω‖ * Y ω ≤ Real.exp (-(d * Y ω)) * Y ω :=
        mul_le_mul_of_nonneg_right ((hFNorm b hbr ω hyo hwo).trans hE) hyo
      _ ≤ d⁻¹ := by
        rw [Real.exp_neg,mul_comm,← div_eq_mul_inv,inv_eq_one_div,
           div_le_div_iff₀ (Real.exp_pos _) hd, one_mul]
        have hh := Real.add_one_le_exp (d * Y ω)
        linarith [mul_comm d (Y ω)]
  have hDiff (ω : Ω) (b : ℂ) : HasDerivAt (F · ω) (D b ω) b := by
    have hLin : HasDerivAt (fun x : ℂ => -x * (↑(Y ω):ℂ)) (-(↑(Y ω):ℂ)) b := by
      simpa only [id_eq,one_mul,neg_mul,mul_neg] using ((hasDerivAt_id b).mul_const (-(↑(Y ω):ℂ)))
    convert hLin.cexp.const_mul (w ω) using 1 <;> try rfl
    dsimp only [D,F]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNs
    (Eventually.of_forall hFm) hFin (hDm z) hBound (integrable_const _)
    (Eventually.of_forall (fun ω b _ => hDiff ω b))).2.differentiableAt

theorem solution
    (μ : ℝ → Measure (NNReal × NNReal))
    (hF : ∀ t, IsFiniteMeasure (μ t))
    (hMass : ∀ t, μ t univ ≤ 1)
    (hZero : μ 0 = Measure.dirac (0,0))
    (G : (ℂ × ℂ) → ℝ → ℂ)
    (hG : ∀ p t, G p t = ∫ y, Complex.exp
      (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ t)
    (hTime : ∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re → Continuous (G p))
    (hSem : ∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re →
      ∀ s t, 0 ≤ s → 0 ≤ t → G p (s+t) = G p s * G p t) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re →
        ∀ t, 0 ≤ t → G p t = Complex.exp (-(↑t:ℂ) * k p.1 p.2)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      ∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re} := by
  let S : Set (ℂ × ℂ) := {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re}
  let g (p : S) (t : ℝ) := G p t
  have hg (p : S) : Continuous (g p) := hTime p p.property.1 p.property.2
  have hz (p : S) : g p 0 = 1 := by
    dsimp only [g]
    rw [hG,hZero]
    simp
  have hm (p : S) := hSem p p.property.1 p.property.2
  have hc (T : ℝ) : Continuous (fun p : S => g p T) := by
    letI := hF T
    have hC := (finiteMeasureBivariateComplexLaplaceContinuousV1 (μ T)).domRestrict
    change Continuous (fun p : S => ∫ y, Complex.exp
      (-(p.val.1 * (↑(y.1:ℝ):ℂ) + p.val.2 * (↑(y.2:ℝ):ℂ))) ∂μ T) at hC
    simpa only [g,hG] using hC
  have hb (p : S) (T : ℝ) : ‖g p T‖ ≤ 1 := by
    letI := hF T
    rw [show g p T = G p T from rfl, hG]
    have hB (y : NNReal × NNReal) : ‖Complex.exp
        (-(p.val.1 * (↑(y.1:ℝ):ℂ) + p.val.2 * (↑(y.2:ℝ):ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,neg_nonpos]
      exact add_nonneg (mul_nonneg p.property.1 y.1.2) (mul_nonneg p.property.2 y.2.2)
    calc
      _ ≤ ∫ y, ‖Complex.exp (-(p.val.1 * (↑(y.1:ℝ):ℂ) +
          p.val.2 * (↑(y.2:ℝ):ℂ)))‖ ∂μ T := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : NNReal × NNReal, (1:ℝ) ∂μ T :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
          (Eventually.of_forall hB)
      _ ≤ 1 := by
        simp only [integral_const,smul_eq_mul,mul_one,Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hMass T)
  obtain ⟨k,hkc,he,_⟩ := continuousParameterizedComplexSemigroupExponentV1 g hg hz hm
    (fun T _ => hc T) (continuousIntegralOfBoundedParameterizedTransformsV1 g hg
      (fun T _ => hc T) (fun p T _ => hb p T))
  classical
  let K (a b : ℂ) : ℂ := if hp : (a,b) ∈ S then k ⟨(a,b),hp⟩ else 0
  have hEq (p : S) : K p.val.1 p.val.2 = k p := by simp [K,p.property]
  have hCon : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S => K p.val.1 p.val.2)
    simpa only [hEq] using hkc
  have hExp (p : ℂ × ℂ) (ha : 0 ≤ p.1.re) (hb : 0 ≤ p.2.re) (t : ℝ) (ht : 0 ≤ t) :
      G p t = Complex.exp (-(↑t:ℂ) * K p.1 p.2) := by
    rw [hEq (⟨p,⟨ha,hb⟩⟩ : S)]
    exact he ⟨p,⟨ha,hb⟩⟩ t ht
  refine ⟨K,hExp,hCon,?_⟩
  intro a ha b hb
  change 0 < b.re at hb
  have hnh : {b : ℂ | 0 < b.re} ∈ 𝓝 b :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb
  have hKa : ContinuousAt (K a) b := by
    have hcomp : ContinuousOn (K a) {b : ℂ | 0 < b.re} := by
      apply hCon.comp (continuous_const.prodMk continuous_id).continuousOn
      intro y hy
      exact ⟨ha,hy.le⟩
    exact (hcomp b hb).continuousAt hnh
  have hDiff (t : ℝ) (ht : 0 < t) :
      DifferentiableAt ℂ (fun z : ℂ => G (a,z) t) b := by
    letI := hF t
    let Y (y : NNReal × NNReal) := (y.2:ℝ)
    let w (y : NNReal × NNReal) := Complex.exp (-a * (↑(y.1:ℝ):ℂ))
    have hw (y : NNReal × NNReal) : ‖w y‖ ≤ 1 := by
      dsimp only [w]
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,neg_nonpos]
      exact mul_nonneg ha y.1.2
    have hd := finiteMeasureBoundedWeightedComplexLaplaceDifferentiableV1 (μ t) Y w
      (by dsimp only [Y]; fun_prop) (Eventually.of_forall (fun y => y.2.2))
      (by dsimp only [w]; fun_prop) (Eventually.of_forall hw) b hb
    convert hd using 1
    funext z
    rw [hG]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [Y,w]
    rw [← Complex.exp_add]
    congr 1
    ring
  apply (differentiableExponentFromSmallTimeTransformV1 (K a) (fun t z => G (a,z) t) b hKa hDiff ?_).differentiableWithinAt
  intro t ht
  exact (show ∀ᶠ z : ℂ in 𝓝 b, 0 < z.re from hnh).mono (fun z hz => hExp (a,z) ha hz.le t ht.le)
