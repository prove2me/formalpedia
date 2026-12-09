-- Prove2me | solution 1 for Noba2021.Bridges.clippedStepCashExpectation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:39:10.287684+00:00
-- url     : https://prove2.me/submissions/280583e5-4afb-4a63-b913-0e87155712ed

import Theorems.hex_1e.hex_c8.Thm_Noba2021_Bridges_clippedQuadraticCashIdentity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (U Z : Ω → ℝ)
    (hU : Measurable U) (hband : ∀ ω, U ω ∈ Icc 0 a)
    (hZ : Integrable Z P) (hind : IndepFun (fun ω => a-2*U ω) Z P) :
    let V := fun ω => min a (max 0 (U ω+Z ω))
    let l := fun ω => max 0 (U ω+Z ω-a)
    let r := fun ω => max 0 (-(U ω+Z ω))
    let f := fun u : ℝ => u*(a-u)
    let k := fun z : ℝ => min (z^2) (2*a*|z|)
    a * (∫ ω, l ω+r ω ∂P) ≤
      (∫ ω, f (V ω) ∂P)-(∫ ω, f (U ω) ∂P)+a*|∫ ω, Z ω ∂P| + ∫ ω, k (Z ω) ∂P := by
  dsimp only
  let V (ω : Ω) := min a (max 0 (U ω+Z ω))
  let l (ω : Ω) := max 0 (U ω+Z ω-a)
  let r (ω : Ω) := max 0 (-(U ω+Z ω))
  let f (z : ℝ) := z*(a-z)
  let k (z : ℝ) := min (z^2) (2*a*|z|)
  let g (ω : Ω) := a-2*U ω
  let F (u : ℝ) := if u < 0 then a*u else if a < u then a*(a-u) else u*(a-u)
  have hc := Noba2021.Bridges.clippedQuadraticCashIdentity a ha
  have hf (x : ℝ) (hx : x ∈ Icc 0 a) : F x = f x := by simp [F,f,if_neg hx.1.not_gt,if_neg hx.2.not_gt]
  have hV (ω : Ω) : V ω ∈ Icc 0 a := ⟨le_min ha.le (le_max_left _ _),min_le_left _ _⟩
  have hVm : AEMeasurable V P := aemeasurable_const.min (aemeasurable_const.max (hU.aemeasurable.add hZ.aemeasurable))
  have hI (W : Ω → ℝ) (hm : AEMeasurable W P) (hb : ∀ ω, W ω ∈ Icc 0 a) :
      Integrable (fun ω => f (W ω)) P := by
    have hh : Continuous f := by unfold f; fun_prop
    refine (integrable_const (a^2/4)).mono' (hh.measurable.comp_aemeasurable hm).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by
      have h := hc.2.2 (W ω) (hb ω)
      change 0 ≤ F (W ω) ∧ F (W ω) ≤ a^2/4 at h
      rw [hf _ (hb ω)] at h
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2)
  have hIU := hI U hU.aemeasurable hband
  have hIV := hI V hVm hV
  have hg (ω : Ω) : |g ω| ≤ a := by
    apply abs_le.mpr
    dsimp [g]
    exact ⟨by linarith [(hband ω).2],by linarith [(hband ω).1]⟩
  have hmG : Measurable g := measurable_const.sub (measurable_const.mul hU)
  have hIg : Integrable g P := (integrable_const a).mono' hmG.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hg ω))
  have hIgZ : Integrable (fun ω => g ω*Z ω) P := hind.integrable_mul hIg hZ
  have hk : Integrable (fun ω => k (Z ω)) P := by
    have hkm : Continuous k := by unfold k; fun_prop
    refine (hZ.abs.const_mul (2*a)).mono'
      (hkm.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ k (Z ω) by dsimp [k]; positivity)]
    exact min_le_right _ _
  have hu : Integrable U P := (integrable_const a).mono' hU.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hband ω).1]; exact (hband ω).2))
  have hl : Integrable l P := (integrable_const (0:ℝ)).sup ((hu.add hZ).sub (integrable_const a))
  have hr : Integrable r P := (integrable_const (0:ℝ)).sup (hu.add hZ).neg
  have hp (ω : Ω) : a*(l ω+r ω) ≤ f (V ω)-f (U ω)-g ω*Z ω+k (Z ω) := by
    have h1 := hc.1 (U ω+Z ω)
    change F (V ω) = F (U ω+Z ω)+a*(l ω+r ω) at h1
    rw [hf _ (hV ω)] at h1
    have h2 := hc.2.1 (U ω) (hband ω) (Z ω)
    change F (U ω)+g ω*Z ω-k (Z ω) ≤ F (U ω+Z ω) at h2
    rw [hf _ (hband ω)] at h2
    linarith
  have hi := integral_mono ((hl.add hr).const_mul a) (((hIV.sub hIU).sub hIgZ).add hk) hp
  have hfint : |∫ ω, g ω ∂P| ≤ a := by
    have hh := norm_integral_le_of_norm_le (f := g) (integrable_const (μ := P) a)
      (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hg ω))
    simpa [Real.norm_eq_abs] using hh
  have hi' : (∫ ω, g ω*Z ω ∂P) = (∫ ω, g ω ∂P)*(∫ ω, Z ω ∂P) :=
    hind.integral_mul_eq_mul_integral hmG.aestronglyMeasurable hZ.aestronglyMeasurable
  have hmul := mul_le_mul_of_nonneg_right hfint (abs_nonneg (∫ ω, Z ω ∂P))
  have hminor : -((∫ ω, g ω ∂P)*(∫ ω, Z ω ∂P)) ≤ a*|∫ ω, Z ω ∂P| := by
    apply (neg_le_abs _).trans
    rwa [abs_mul]
  change a * (∫ ω, l ω+r ω ∂P) ≤
    (∫ ω, f (V ω) ∂P)-(∫ ω, f (U ω) ∂P)+a*|∫ ω, Z ω ∂P| + ∫ ω, k (Z ω) ∂P
  change (∫ ω, a*(l ω+r ω) ∂P) ≤
    ∫ ω, f (V ω)-f (U ω)-g ω*Z ω+k (Z ω) ∂P at hi
  have hadd :
      (∫ ω, f (V ω)-f (U ω)-g ω*Z ω+k (Z ω) ∂P) =
      (∫ ω, f (V ω)-f (U ω)-g ω*Z ω ∂P)+(∫ ω, k (Z ω) ∂P) :=
    integral_add (f := fun ω => f (V ω)-f (U ω)-g ω*Z ω)
      (g := fun ω => k (Z ω)) ((hIV.sub hIU).sub hIgZ) hk
  have hsub :
      (∫ ω, f (V ω)-f (U ω)-g ω*Z ω ∂P) =
      (∫ ω, f (V ω)-f (U ω) ∂P)-(∫ ω, g ω*Z ω ∂P) :=
    integral_sub (f := fun ω => f (V ω)-f (U ω)) (g := fun ω => g ω*Z ω)
      (hIV.sub hIU) hIgZ
  rw [integral_const_mul,hadd,hsub,integral_sub hIV hIU,hi'] at hi
  linarith
