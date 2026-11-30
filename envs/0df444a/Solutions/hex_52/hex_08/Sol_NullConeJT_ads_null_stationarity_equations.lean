-- Prove2me | solution 1 for NullConeJT.ads_null_stationarity_equations
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:45:00.891139+00:00
-- url     : https://prove2.me/submissions/cc790193-4136-497b-a6d6-742b0cd1134a

import Theorems.hex_29.hex_af.Thm_NullConeJT_stationary_action_determines_spin_and_curvature
import Theorems.hex_ac.hex_1e.Thm_NullConeJT_global_ads_chart_and_incoming_null_rays
import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Function MeasureTheory Set NullConeJT
open scoped ContDiff Topology

private theorem continuousRight {f : Point → ℝ} {n : WithTop ℕ∞}
    (h : ContDiff ℝ n f) (hn : n ≠ 0) : Continuous (rightDerivative f) :=
  (h.continuous_fderiv hn).clm_apply continuous_const

private theorem vanishOutside {X E : Type*} [TopologicalSpace X] [Zero E] {f : X → E}
    {p : X} (hp : p ∉ tsupport f) : f p = 0 := by
  by_contra h
  exact hp (subset_closure (show p ∈ Function.support f from h))

private theorem integrableSupported {f : Point → ℝ} {K : Set Point} (compact : IsCompact K)
    (continuous : ContinuousOn f K) (outside : ∀ p ∉ K, f p = 0) : Integrable f := by
  have indicator : K.indicator f = f := by
    funext p
    by_cases hp : p ∈ K
    · exact Set.indicator_of_mem hp f
    · rw [Set.indicator_of_notMem hp, outside p hp]
  rw [← indicator]
  exact (integrable_indicator_iff compact.measurableSet).2
    (continuous.integrableOn_compact compact)

private theorem eqOn_of_stationaryDensity (D : Set Point) (openD : IsOpen D)
    (base A B : Point → ℝ) (boundary : ℝ)
    (varied : (Point → ℝ) → ℝ → Point → ℝ)
    (baseInt : IntegrableOn base D) (contA : ContinuousOn A D) (regB : ContDiff ℝ 1 B)
    (densityChange : ∀ test, ContDiff ℝ ∞ test → ∀ t p, p ∈ D →
      varied test t p = base p + t * (A p * test p + B p * rightDerivative test p))
    (stationary : stationaryInterior D fun test t => (∫ p in D, varied test t p) + boundary) :
    EqOn (fun p => A p - rightDerivative B p) (fun _ => 0) D := by
  let R := fun p => A p - rightDerivative B p
  have contB := continuousRight regB one_ne_zero
  have contR : ContinuousOn R D := contA.sub contB.continuousOn
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Point)) ?_ openD contR continuousOn_const
  apply (ae_restrict_iff' openD.measurableSet).mpr
  refine openD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (contR.locallyIntegrableOn openD.measurableSet) ?_
  intro test smooth compact supp
  let K := tsupport test
  let F := fun p => A p * test p
  let G := fun p => B p * rightDerivative test p
  let J := fun p => rightDerivative B p * test p
  have offTest (p : Point) (hp : p ∉ K) : test p = 0 := vanishOutside hp
  have offDerivative (p : Point) (hp : p ∉ K) : rightDerivative test p = 0 := by
    have h : p ∉ tsupport (fderiv ℝ test) := fun h => hp (tsupport_fderiv_subset ℝ h)
    rw [rightDerivative, vanishOutside h]
    rfl
  have offF (p : Point) (hp : p ∉ K) : F p = 0 := by simp [F, offTest p hp]
  have offG (p : Point) (hp : p ∉ K) : G p = 0 := by simp [G, offDerivative p hp]
  have offJ (p : Point) (hp : p ∉ K) : J p = 0 := by simp [J, offTest p hp]
  have fInt : Integrable F :=
    integrableSupported compact ((contA.mono supp).mul smooth.continuous.continuousOn) offF
  have gInt : Integrable G :=
    integrableSupported compact ((regB.continuous.mul (continuousRight smooth (by simp))).continuousOn) offG
  have jInt : Integrable J :=
    integrableSupported compact ((contB.mul smooth.continuous).continuousOn) offJ
  have bTestInt : Integrable (fun p => B p * test p) :=
    (regB.continuous.mul smooth.continuous).integrable_of_hasCompactSupport compact.mul_left
  have gParts : (∫ p, G p) = -∫ p, J p := by
    letI : (volume : Measure Point).IsAddLeftInvariant := ⟨fun g => by
      change Measure.map (Prod.map (fun x : ℝ => g.1 + x) (fun y : ℝ => g.2 + y))
        ((volume : Measure ℝ).prod volume) = (volume : Measure ℝ).prod volume
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        map_add_left_eq_self, map_add_left_eq_self]⟩
    letI : (volume : Measure Point).IsAddHaarMeasure := Measure.IsAddHaarMeasure.mk
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable jInt gInt bTestInt
      (fun p _ => regB.differentiable one_ne_zero p) (fun p _ => smooth.differentiable (by simp) p)
  have gOnParts : (∫ p in D, G p) = -∫ p in D, J p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => offG p fun h => hp (supp h)),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => offJ p fun h => hp (supp h))]
    exact gParts
  let firstVariation := ∫ p in D, F p + G p
  have curve :
      (fun t => (∫ p in D, varied test t p) + boundary) =
        fun t => (∫ p in D, base p) + boundary + t * firstVariation := by
    funext t
    rw [setIntegral_congr_fun openD.measurableSet (densityChange test smooth t)]
    have split : (∫ p in D, base p + t * (F p + G p)) =
        (∫ p in D, base p) + ∫ p in D, t * (F p + G p) :=
      integral_add baseInt ((fInt.add gInt).integrableOn.const_mul t)
    change (∫ p in D, base p + t * (F p + G p)) + boundary = _
    rw [split, integral_const_mul]
    dsimp [firstVariation]
    ring
  have derivative : HasDerivAt (fun t => (∫ p in D, varied test t p) + boundary) firstVariation 0 := by
    rw [curve]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const firstVariation).const_add
      ((∫ p in D, base p) + boundary))
  have zero := derivative.unique (stationary test smooth compact supp)
  have withoutBoundary : (∫ p in D, test p * R p) = firstVariation := by
    calc
      (∫ p in D, test p * R p) = ∫ p in D, F p - J p :=
        setIntegral_congr_fun openD.measurableSet (fun p _ => by dsimp [F, J, R]; ring)
      _ = (∫ p in D, F p) - ∫ p in D, J p := integral_sub fInt.integrableOn jInt.integrableOn
      _ = firstVariation := by
        dsimp [firstVariation]
        rw [integral_add fInt.integrableOn gInt.integrableOn, gOnParts, sub_eq_add_neg]
  change (∫ p, test p * R p) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := D) (fun p hp => show test p * R p = 0 by rw [offTest p (fun h => hp (supp h)), zero_mul]),
    withoutBoundary]
  exact zero

private theorem onTimeLine {f : Point → ℝ} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem onSpaceLine {f : Point → ℝ} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (p.1, x)) (fderiv ℝ f p (0, 1)) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private theorem rightDerivative_sum (f : Point → ℝ) (p : Point) :
    rightDerivative f p = fderiv ℝ f p (1, 0) + fderiv ℝ f p (0, 1) := by
  unfold rightDerivative
  rw [← map_add]
  congr 1
  ext <;> norm_num

private theorem exterior_shift (a : OneForm) (test : Point → ℝ) (t : ℝ) (p : Point)
    (ha : DifferentiableAt ℝ a p) (ht : DifferentiableAt ℝ test p) :
    exterior (nullShift a test t) p = exterior a p - t * rightDerivative test p := by
  have dtime := onTimeLine ha.snd
  have dspace := onSpaceLine ha.fst
  have dtestTime := onTimeLine ht
  have dtestSpace := onSpaceLine ht
  unfold exterior
  dsimp only [nullShift]
  have shiftedTime : HasDerivAt (fun x => (a (x, p.2)).2 - t * test (x, p.2))
      (fderiv ℝ (fun q => (a q).2) p (1, 0) - t * fderiv ℝ test p (1, 0)) p.1 :=
    dtime.sub (dtestTime.const_mul t)
  have shiftedSpace : HasDerivAt (fun x => (a (p.1, x)).1 + t * test (p.1, x))
      (fderiv ℝ (fun q => (a q).1) p (0, 1) + t * fderiv ℝ test p (0, 1)) p.2 :=
    dspace.add (dtestSpace.const_mul t)
  rw [shiftedTime.deriv, shiftedSpace.deriv, dtime.deriv, dspace.deriv, rightDerivative_sum]
  ring

private theorem scalar_shear (L : ℝ) (φ test : Point → ℝ) (t : ℝ) (p : Point)
    (hscale : adsScale L p ≠ 0) (hφ : DifferentiableAt ℝ φ p) :
    scalarDensity (nullShift (adsTimeForm L) test t) (nullShift (adsSpaceForm L) test t) φ p =
      scalarDensity (adsTimeForm L) (adsSpaceForm L) φ p -
        t * test p * (rightDerivative φ p) ^ 2 / adsScale L p := by
  let s := adsScale L p
  let χ := t * test p
  let grad : ℝ × ℝ := (fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))
  have volumeSame : wedge (s + χ, -χ) (χ, s - χ) = s * s := by simp [wedge]; ring
  have algebra :
      -(1 / 2) * (-((wedge grad (χ, s - χ) / (s * s)) ^ 2) +
                  (wedge (s + χ, -χ) grad / (s * s)) ^ 2) * (s * s) =
      -(1 / 2) * (-((wedge grad (0, s) / (s * s)) ^ 2) +
                  (wedge (s, 0) grad / (s * s)) ^ 2) * (s * s) -
        χ * (grad.1 + grad.2) ^ 2 / s := by
    have hs : s ≠ 0 := hscale
    simp only [wedge, mul_zero, zero_mul, sub_zero]
    field_simp [hs]
    ring
  have d1 := (onTimeLine hφ).deriv
  have d2 := (onSpaceLine hφ).deriv
  simp only [scalarDensity, d1, d2, rightDerivative_sum, nullShift, adsTimeForm, adsSpaceForm,
    zero_sub, zero_add]
  change -(1 / 2) *
      (-((wedge grad (χ, s - χ) / wedge (s + χ, -χ) (χ, s - χ)) ^ 2) +
        (wedge (s + χ, -χ) grad / wedge (s + χ, -χ) (χ, s - χ)) ^ 2) *
        wedge (s + χ, -χ) (χ, s - χ) =
      -(1 / 2) * (-((wedge grad (0, s) / wedge (s, 0) (0, s)) ^ 2) +
        (wedge (s, 0) grad / wedge (s, 0) (0, s)) ^ 2) * wedge (s, 0) (0, s) -
        χ * (grad.1 + grad.2) ^ 2 / s
  rw [volumeSame, show wedge (s, 0) (0, s) = s * s by simp [wedge]]
  exact algebra

private theorem spin_density (L : ℝ) (spin : OneForm) (m : Fin 3 → Point → ℝ)
    (φ test : Point → ℝ) (t : ℝ) (p : Point)
    (hspin : DifferentiableAt ℝ spin p) (ht : DifferentiableAt ℝ test p) :
    density (adsTimeForm L) (adsSpaceForm L) (nullShift spin test t) L m φ p =
      density (adsTimeForm L) (adsSpaceForm L) spin L m φ p +
        t * ((adsScale L p * nullAuxiliary m p) * test p + (-m 2 p) * rightDerivative test p) := by
  have hExt := exterior_shift spin test t p hspin ht
  simp [density, Fin.sum_univ_three, constraints, hExt]
  simp [wedge, adsTimeForm, adsSpaceForm, nullShift, nullAuxiliary]
  ring

private theorem shear_density (L : ℝ) (spin : OneForm) (m : Fin 3 → Point → ℝ)
    (φ test : Point → ℝ) (t : ℝ) (p : Point)
    (he0 : DifferentiableAt ℝ (adsTimeForm L) p) (he1 : DifferentiableAt ℝ (adsSpaceForm L) p)
    (hφ : DifferentiableAt ℝ φ p) (ht : DifferentiableAt ℝ test p)
    (hscale : adsScale L p ≠ 0) (hspin : spin p = (Real.tan p.2, 0)) :
    density (nullShift (adsTimeForm L) test t) (nullShift (adsSpaceForm L) test t) spin L m φ p =
      density (adsTimeForm L) (adsSpaceForm L) spin L m φ p +
        t * ((-Real.tan p.2 * nullAuxiliary m p -
          (rightDerivative φ p) ^ 2 / adsScale L p) * test p + (-nullAuxiliary m p) * rightDerivative test p) := by
  have htime := exterior_shift (adsTimeForm L) test t p he0 ht
  have hspace := exterior_shift (adsSpaceForm L) test t p he1 ht
  have hscalar := scalar_shear L φ test t p hscale hφ
  simp [density, Fin.sum_univ_three, constraints, htime, hspace, hscalar]
  simp [hspin, wedge, adsTimeForm, adsSpaceForm, nullShift, nullAuxiliary]
  ring

theorem solution (D : Set Point) (L : ℝ) (spin : OneForm)
    (m : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ)
    (stationary : JTAdsNullStationary D L spin m φ boundary) :
    ∀ p ∈ D,
      rightDerivative (m 2) p + adsScale L p * nullAuxiliary m p = 0 ∧
      rightDerivative (nullAuxiliary m) p - Real.tan p.2 * nullAuxiliary m p =
        (rightDerivative φ p) ^ 2 / adsScale L p := by
  have cosPos (p : Point) (hp : p ∈ D) : 0 < Real.cos p.2 :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (stationary.strip p hp))
  have hscale (p : Point) (hp : p ∈ D) : adsScale L p ≠ 0 :=
    div_ne_zero stationary.radius.ne' (cosPos p hp).ne'
  have nondegenerate (p : Point) (hp : p ∈ D) :
      wedge ((adsTimeForm L) p) ((adsSpaceForm L) p) ≠ 0 := by
    simpa [adsTimeForm, adsSpaceForm, wedge] using mul_ne_zero (hscale p hp) (hscale p hp)
  have elimination := NullConeJT.stationary_action_determines_spin_and_curvature D stationary.openD
    (adsTimeForm L) (adsSpaceForm L) spin L stationary.radius m φ boundary nondegenerate
    stationary.continuousConstraints stationary.integrableDensity stationary.multiplier
  have chart := NullConeJT.global_ads_chart_and_incoming_null_rays L (Real.pi / 4) stationary.radius
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have spinValue (p : Point) (hp : p ∈ D) : spin p = (Real.tan p.2, 0) := by
    have c := (chart.1 p (stationary.strip p hp)).1
    exact ((((elimination p hp).2 (Real.tan p.2, 0)).1
      ⟨c 0, c 1⟩)).symm
  have scaleRegular (p : Point) (hp : p ∈ D) : DifferentiableAt ℝ (adsScale L) p := by
    have h : DifferentiableAt ℝ (fun s : ℝ => L / Real.cos s) p.2 :=
      (differentiableAt_const L).div Real.differentiable_cos.differentiableAt (cosPos p hp).ne'
    exact h.comp p differentiable_snd.differentiableAt
  have contScale : ContinuousOn (adsScale L) D :=
    continuousOn_const.div (Real.continuous_cos.comp continuous_snd).continuousOn
      (fun p hp => (cosPos p hp).ne')
  have contTan : ContinuousOn (fun p : Point => Real.tan p.2) D := by
    simp only [Real.tan_eq_sin_div_cos]
    exact (Real.continuous_sin.comp continuous_snd).continuousOn.div
      (Real.continuous_cos.comp continuous_snd).continuousOn (fun p hp => (cosPos p hp).ne')
  have contY := stationary.auxiliaryRegular.continuous.continuousOn (s := D)
  have spinEq := eqOn_of_stationaryDensity D stationary.openD
    (density (adsTimeForm L) (adsSpaceForm L) spin L m φ)
    (fun p => adsScale L p * nullAuxiliary m p) (fun p => -m 2 p) boundary
    (fun test t => density (adsTimeForm L) (adsSpaceForm L) (nullShift spin test t) L m φ)
    stationary.integrableDensity (contScale.mul contY) ((stationary.dilatonRegular.of_le (by norm_num)).neg)
    (fun test smooth t p hp => spin_density L spin m φ test t p
      (stationary.spinRegular.differentiableAt (stationary.openD.mem_nhds hp))
      (smooth.differentiable (by simp) p)) stationary.spinVariation
  have shearEq := eqOn_of_stationaryDensity D stationary.openD
    (density (adsTimeForm L) (adsSpaceForm L) spin L m φ)
    (fun p => -Real.tan p.2 * nullAuxiliary m p - (rightDerivative φ p) ^ 2 / adsScale L p)
    (fun p => -nullAuxiliary m p) boundary
    (fun test t => density (nullShift (adsTimeForm L) test t)
      (nullShift (adsSpaceForm L) test t) spin L m φ)
    stationary.integrableDensity ((contTan.neg.mul contY).sub
      (((continuousRight stationary.matterRegular one_ne_zero).continuousOn.pow 2).div contScale hscale))
    (stationary.auxiliaryRegular.neg)
    (fun test smooth t p hp => shear_density L spin m φ test t p
      ((scaleRegular p hp).prodMk (differentiableAt_const 0))
      ((differentiableAt_const 0).prodMk (scaleRegular p hp)) (stationary.matterRegular.differentiable one_ne_zero p)
      (smooth.differentiable (by simp) p) (hscale p hp) (spinValue p hp))
    stationary.shearVariation
  intro p hp
  have spinPoint := spinEq hp
  have shearPoint := shearEq hp
  change adsScale L p * nullAuxiliary m p - rightDerivative (fun p => -m 2 p) p = 0 at spinPoint
  change -Real.tan p.2 * nullAuxiliary m p - (rightDerivative φ p) ^ 2 / adsScale L p -
    rightDerivative (fun p => -nullAuxiliary m p) p = 0 at shearPoint
  have negRight {f : Point → ℝ} (hf : DifferentiableAt ℝ f p) :
      rightDerivative (fun q => -f q) p = -rightDerivative f p := by
    have h : HasFDerivAt (fun q => -f q) (-(fderiv ℝ f p)) p := hf.hasFDerivAt.neg
    unfold rightDerivative
    rw [h.fderiv]
    rfl
  rw [negRight (stationary.dilatonRegular.differentiable (by norm_num) p)] at spinPoint
  rw [negRight (stationary.auxiliaryRegular.differentiable one_ne_zero p)] at shearPoint
  constructor <;> linarith
