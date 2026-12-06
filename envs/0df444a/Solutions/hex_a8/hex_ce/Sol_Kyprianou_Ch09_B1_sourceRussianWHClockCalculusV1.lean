-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianWHClockCalculusV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:47:54.901545+00:00
-- url     : https://prove2.me/submissions/1ff25161-c76d-4276-bc8e-42fbf962c703

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Kyprianou.Ch09.B1

private theorem independentClockIntegralPair
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S D : Ω → ℝ) (x z φ : ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P)
    (hInd : IndepFun S D P)
    (hφ : 0 < φ) (hSLaw : P.map S = expMeasure φ)
    (hExp : Integrable Real.exp (expMeasure φ)) :
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      ∫ u, Real.exp (max x u) * (P.map D).real (Ioi (z - max x u + u)) ∂expMeasure φ := by
  let ν := expMeasure φ
  let κ := P.map D
  let H : ℝ × ℝ → ℝ := fun p =>
    if z - max x p.1 + p.1 < p.2 then Real.exp (max x p.1) else 0
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hφ
  haveI : IsProbabilityMeasure κ := Measure.isProbabilityMeasure_map hD
  have hm : Measurable H := by
    apply Measurable.ite _ _ measurable_const
    · apply measurableSet_lt <;> fun_prop
    · fun_prop
  have hI : Integrable H (ν.prod κ) := by
    have hb : Integrable (fun p : ℝ × ℝ => Real.exp x + Real.exp p.1) (ν.prod κ) :=
      (integrable_const (Real.exp x)).add (hExp.comp_fst κ)
    apply hb.mono' hm.aestronglyMeasurable
    filter_upwards with p
    by_cases hp : z - max x p.1 + p.1 < p.2
    · simp only [H, if_pos hp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rcases le_total x p.1 with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · simp only [H, if_neg hp, norm_zero]
      positivity
  have hIntegrand : (fun ω => if z < D ω + (max x (S ω) - S ω) then
      Real.exp (max x (S ω)) else 0) = fun ω => H (S ω, D ω) := by
    funext ω
    simp only [H]
    have hle : z < D ω + (max x (S ω) - S ω) ↔ z - max x (S ω) + S ω < D ω := by
      constructor <;> intro h <;> linarith
    by_cases h : z < D ω + (max x (S ω) - S ω)
    · rw [if_pos h, if_pos (hle.mp h)]
    · rw [if_neg h, if_neg (fun hh => h (hle.mpr hh))]
  rw [hIntegrand, ← integral_map (hS.prodMk hD) hm.aestronglyMeasurable,
    hInd.map_prod_eq_prod_map_map hS hD, hSLaw]
  change (∫ p, H p ∂ν.prod κ) = _
  rw [integral_prod H hI]
  apply integral_congr_ae
  filter_upwards with u
  have heq : (fun y => H (u, y)) =
      (Ioi (z - max x u + u)).indicator (fun _ => Real.exp (max x u)) := by
    funext y
    rfl
  rw [heq, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]

private theorem strictDrawdownTailFromCDF (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q φ : ℝ) (W : ℝ → ℝ) (hν : ν (Iio 0) = 0)
    (hNeg : ∀ y < 0, W y = 0)
    (hCDF : ∀ y ≥ 0, cdf ν y = q / φ * W y - q * ∫ s in (0 : ℝ)..y, W s) :
    ∀ y, ν.real (Ioi y) = scaleZ q W y - q / φ * W y := by
  intro y
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  by_cases hy : 0 ≤ y
  · rw [hCDF y hy]
    simp only [scaleZ, max_eq_left hy]
    ring
  · have hy' : y < 0 := lt_of_not_ge hy
    have h0 : ν (Iic y) = 0 := measure_mono_null (Iic_subset_Iio.2 hy') hν
    rw [cdf_eq_real, Measure.real, h0, ENNReal.toReal_zero, hNeg y hy']
    simp [scaleZ, max_eq_right hy'.le]

private theorem exponentialClockSplit (p x z : ℝ) (G : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) :
    (∫ s, Real.exp (max x s) * G (z - max x s + s) ∂expMeasure p) =
      Real.exp x * ((∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
        Real.exp (-p * x) * (p * G z / (p - 1))) := by
  let H : ℝ → ℝ := fun s => Real.exp (max x s) * G (z - max x s + s)
  let L : ℝ → ℝ := fun s => p * Real.exp (-p * s) * G (z - x + s)
  let Q : ℝ → ℝ := fun s => p * Real.exp (-p * s) * H s
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpdf : Measurable (exponentialPDF p) :=
    (measurable_exponentialPDFReal p).ennreal_ofReal
  have hdens : (∫ s, H s ∂expMeasure p) = ∫ s in Ici (0 : ℝ), Q s := by
    change (∫ s, H s ∂volume.withDensity (exponentialPDF p)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hpdf
      (Eventually.of_forall (fun s => ENNReal.ofReal_lt_top)) H,
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : 0 ≤ s
    · rw [indicator_of_mem (Set.mem_Ici.mpr hs), exponentialPDF_of_nonneg hs, ENNReal.toReal_ofReal
        (mul_nonneg hp0.le (Real.exp_nonneg _))]
      simp only [smul_eq_mul, Q, neg_mul]
    · rw [indicator_of_notMem (show s ∉ Ici (0 : ℝ) from hs),
        exponentialPDF_of_neg (lt_of_not_ge hs)]
      simp
  have hL : EqOn Q (fun s => Real.exp x * L s) (Icc 0 x) := by
    intro s hs
    dsimp [Q, H, L]
    rw [max_eq_left hs.2]
    ring
  have hR : EqOn Q (fun s => p * G z * Real.exp ((1 - p) * s)) (Ioi x) := by
    intro s hs
    dsimp [Q, H]
    rw [max_eq_right hs.le, sub_add_cancel]
    have he : Real.exp (-p * s) * Real.exp s = Real.exp ((1 - p) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      p * Real.exp (-p * s) * (Real.exp s * G z) =
          p * G z * (Real.exp (-p * s) * Real.exp s) := by ring
      _ = _ := by rw [he]
  have hLI : IntegrableOn Q (Icc 0 x) := by
    have hI : IntegrableOn L (Icc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx (by finiteness)).mp hInt
    have hL' : IntegrableOn (fun s => Real.exp x * L s) (Icc 0 x) := hI.const_mul _
    exact hL'.congr_fun hL.symm measurableSet_Icc
  have hRI : IntegrableOn Q (Ioi x) := by
    have hR' : IntegrableOn (fun s => p * G z * Real.exp ((1-p)*s)) (Ioi x) :=
      (integrableOn_exp_mul_Ioi (by linarith : 1 - p < 0) x).const_mul _
    exact hR'.congr_fun hR.symm measurableSet_Ioi
  have hU : Icc (0 : ℝ) x ∪ Ioi x = Ici 0 := by
    ext s
    constructor
    · rintro (hs | hs)
      · exact hs.1
      · exact hx.trans hs.le
    · intro hs
      rcases le_or_gt s x with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
  have hd : Disjoint (Icc (0 : ℝ) x) (Ioi x) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.not_ge h₁.2)
  change (∫ s, H s ∂expMeasure p) = _
  rw [hdens, ← hU, setIntegral_union hd measurableSet_Ioi hLI hRI,
    setIntegral_congr_fun measurableSet_Icc hL, setIntegral_congr_fun measurableSet_Ioi hR,
    integral_const_mul, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx,
    integral_exp_mul_Ioi (by linarith : 1 - p < 0)]
  have hE : Real.exp ((1 - p) * x) =
      Real.exp x * Real.exp (-p * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1n : 1 - p ≠ 0 := by linarith
  rw [hE]
  simp only [L]
  field_simp [hp1, hp1n] <;> ring

theorem solution : (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S D : Ω → ℝ) (x z φ : ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P)
    (hInd : IndepFun S D P)
    (hφ : 0 < φ) (hSLaw : P.map S = expMeasure φ)
    (hExp : Integrable Real.exp (expMeasure φ)) ,
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      ∫ u, Real.exp (max x u) * (P.map D).real (Ioi (z - max x u + u)) ∂expMeasure φ) ∧
  (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q φ : ℝ) (W : ℝ → ℝ) (hν : ν (Iio 0) = 0)
    (hNeg : ∀ y < 0, W y = 0)
    (hCDF : ∀ y ≥ 0, cdf ν y = q / φ * W y - q * ∫ s in (0 : ℝ)..y, W s) ,
    ∀ y, ν.real (Ioi y) = scaleZ q W y - q / φ * W y) ∧
  (∀ (p x z : ℝ) (G : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) ,
    (∫ s, Real.exp (max x s) * G (z - max x s + s) ∂expMeasure p) =
      Real.exp x * ((∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
        Real.exp (-p * x) * (p * G z / (p - 1)))) := by
  exact ⟨independentClockIntegralPair, strictDrawdownTailFromCDF, exponentialClockSplit⟩
