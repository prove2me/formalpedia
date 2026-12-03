-- Prove2me | solution 1 for HunterPDE.HeatFourier.heat_Hs_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-03T04:09:50.690065+00:00
-- url     : https://prove2.me/submissions/faa4c7d5-cf09-467a-aacc-69d804a8f999

import Mathlib
import Definitions.hex_ad.hex_f2.Def_HunterPDE_HeatFourier_FourierTransform
import Definitions.hex_30.hex_0a.Def_HunterPDE_HeatFourier_SchwartzCurve

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap Laplacian ENNReal
namespace HunterPDE.HeatFourier.HeatContractionProof
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := 𝓢(E n, ℂ)
abbrev R (n : ℕ) := 𝓢(E n, ℝ)

def frequencyEval (n : ℕ) (k : E n) : S n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ k).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).comp
      (fourierCLM ℂ (S n)))

@[simp] theorem frequencyEval_apply (n : ℕ) (k : E n) (f : S n) :
    frequencyEval n k f = (𝓕 f) k := rfl

/-- A continuous linear observation transports the stipulated Schwartz strong derivative. -/
theorem observe_derivative (n : ℕ) (L : R n →L[ℝ] ℂ) (u : ℝ → R n) (v : R n) (t : ℝ)
    (h : HasStrongDerivWithinAt u v Set.univ t) :
    HasDerivAt (fun r => L (u r)) (L v) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hh : Tendsto (fun h : ℝ => h⁻¹ • (u (t + h) - u t)) (𝓝[≠] 0) (𝓝 v) := by
    unfold HasStrongDerivWithinAt at h
    have hs : {h : ℝ | h ≠ 0 ∧ t + h ∈ Set.univ} = ({0} : Set ℝ)ᶜ := by
      ext r
      simp
    rw [hs] at h
    exact h
  have hm := (L.continuous.tendsto v).comp hh
  simpa only [Function.comp_def, map_smul, map_sub] using hm

/-- The genuine Schwartz Laplacian transforms to its real quadratic frequency multiplier. -/
theorem fourier_laplacian (n : ℕ) (f : S n) (k : E n) :
    (𝓕 (Δ f)) k = -(((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * (𝓕 f) k := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  simp only [fourier_smul, smul_apply,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

/-- Translate the book's normalization and frequency scale to Mathlib's Fourier transform. -/
theorem book_fourier_eq (n : ℕ) (f : S n) (k : E n) :
    fourierTransform n f k = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      (𝓕 f) ((1 / (2 * Real.pi) : ℝ) • k) := by
  unfold fourierTransform
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [real_inner_smul_right, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one]
  rw [real_inner_comm x k, mul_comm (f x)]
  congr 1
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]


/-- View a real Schwartz function as a complex Schwartz function, continuously and linearly. -/
def complexify (n : ℕ) : R n →L[ℝ] S n := SchwartzMap.postcompCLM Complex.ofRealCLM

@[simp] theorem complexify_apply (n : ℕ) (f : R n) (x : E n) :
    complexify n f x = (f x : ℂ) := rfl

open LineDeriv in
/-- Complexification commutes with the actual directional derivative. -/
theorem complexify_lineDeriv (n : ℕ) (f : R n) (m : E n) :
    ∂_{m} (complexify n f) = complexify n (∂_{m} f) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, complexify_apply]
  change fderiv ℝ (fun y => (f y : ℂ)) x m = (fderiv ℝ (f : E n → ℝ) x m : ℂ)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_apply, Function.comp_def] using!
    congrArg (fun L : E n →L[ℝ] ℂ => L m) hd.fderiv

/-- Complexification also commutes with the genuine Schwartz Laplacian. -/
theorem complexify_laplacian (n : ℕ) (f : R n) :
    complexify n (Δ f) = Δ (complexify n f) := by
  simp only [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (E n)),
    map_sum, complexify_lineDeriv]

def realFrequencyEval (n : ℕ) (k : E n) : R n →L[ℝ] ℂ :=
  ((frequencyEval n k).restrictScalars ℝ).comp (complexify n)

@[simp] theorem realFrequencyEval_apply (n : ℕ) (k : E n) (f : R n) :
    realFrequencyEval n k f = (𝓕 (complexify n f)) k := rfl

/-- Dissipative scalar modes contract, using only continuity at the initial time. -/
theorem scalar_norm_contraction (a : ℝ) (ha : 0 ≤ a) (v : ℝ → ℂ)
    (hc : ContinuousOn v (Set.Ici 0))
    (hv : ∀ r : ℝ, 0 < r → HasDerivAt v (-(a : ℂ) * v r) r)
    (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ ‖v 0‖ := by
  let e : ℝ → ℝ := fun r => (v r).re ^ 2 + (v r).im ^ 2
  have hecont : ContinuousOn e (Set.Ici 0) :=
    ((Complex.continuous_re.comp_continuousOn hc).pow 2).add
      ((Complex.continuous_im.comp_continuousOn hc).pow 2)
  have heder (r : ℝ) (hr : 0 < r) : HasDerivAt e (-2 * a * e r) r := by
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    change HasDerivAt (fun r => (v r).re) (-(a : ℂ) * v r).re r at hRe
    change HasDerivAt (fun r => (v r).im) (-(a : ℂ) * v r).im r at hIm
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hRe hIm
    convert! (hRe.pow 2).fun_add (hIm.pow 2) using 1 <;> dsimp [e] <;> ring
  have hepos (r : ℝ) : 0 ≤ e r := by dsimp [e]; positivity
  have heanti : AntitoneOn e (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hecont
    · intro r hr
      exact (heder r (by simpa only [interior_Ici, Set.mem_Ioi] using hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(heder r (by simpa only [interior_Ici, Set.mem_Ioi] using hr)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hepos r)
  have hb := heanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hsq (r : ℝ) : ‖v r‖ ^ 2 = e r := by
    rw [Complex.sq_norm]
    dsimp [e, Complex.normSq]
    ring
  rw [← hsq t, ← hsq 0] at hb
  nlinarith [norm_nonneg (v t), norm_nonneg (v 0)]

/-- The heat PDE yields a nonpositive real generator for every Fourier observation. -/
theorem heat_fourier_norm_le (n : ℕ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Ici 0) f u) (t : ℝ) (ht : 0 ≤ t) (k : E n) :
    ‖(𝓕 (complexify n (u t))) k‖ ≤ ‖(𝓕 (complexify n f)) k‖ := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  let a : ℝ := (2 * Real.pi) ^ 2 * ‖k‖ ^ 2
  have hode (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => realFrequencyEval n k (u r))
      (-(a : ℂ) * realFrequencyEval n k (u r)) r := by
    have hobs := observe_derivative n (realFrequencyEval n k) u (ut r) r
      (hut r (by simpa only [interior_Ici, Set.mem_Ioi] using hr))
    have he := congrArg (fun g : R n => frequencyEval n k (complexify n g))
      (hpde r (by simpa only [interior_Ici, Set.mem_Ioi] using hr))
    simp only [complexify_laplacian, frequencyEval_apply, fourier_laplacian] at he
    change realFrequencyEval n k (ut r) = -(a : ℂ) * realFrequencyEval n k (u r) at he
    rw [he] at hobs
    exact hobs
  have hc : ContinuousOn (fun r => realFrequencyEval n k (u r)) (Set.Ici 0) :=
    (realFrequencyEval n k).continuous.comp_continuousOn hucont
  have hn := scalar_norm_contraction a (by dsimp [a]; positivity) _ hc hode t ht
  simpa only [realFrequencyEval_apply, hinit] using hn

end HunterPDE.HeatFourier.HeatContractionProof
open HunterPDE.HeatFourier HunterPDE.HeatFourier.HeatContractionProof

theorem solution (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hu : IsSchwartzHeatSolution (Set.Ici 0) f u)
    (s t : ℝ) (ht : 0 ≤ t) :
    hsNorm n s (fun x => ((u t x : ℝ) : ℂ)) ≤ hsNorm n s (fun x => ((f x : ℝ) : ℂ)) := by
  have hn (k : E n) : ‖fourierTransform n (complexify n (u t)) k‖ ≤
      ‖fourierTransform n (complexify n f) k‖ := by
    rw [book_fourier_eq, book_fourier_eq, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (heat_fourier_norm_le n f u hu t ht _) (norm_nonneg _)
  have he (k : E n) : ‖fourierTransform n (complexify n (u t)) k‖ₑ ≤
      ‖fourierTransform n (complexify n f) k‖ₑ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hn k)
  change hsNorm n s (complexify n (u t)) ≤ hsNorm n s (complexify n f)
  unfold hsNorm
  gcongr with k
  exact he k
