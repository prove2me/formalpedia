-- Prove2me | solution 1 for KLP2012.Bridges.originalRateMeshCell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:49:59.422219+00:00
-- url     : https://prove2.me/submissions/7e88565c-12fb-48a1-b3ad-c316b25e3210

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b8.hex_32.Thm_KLP2012_Bridges_controlledHJBOneCell
import Theorems.hex_ad.hex_d3.Thm_KLP2012_Bridges_controlledStepRemainder
import Theorems.hex_c6.hex_c9.Thm_KLP2012_Bridges_cumulativeRateRegularity
import Theorems.hex_ea.hex_ab.Thm_KLP2012_Bridges_sourceCellBandBound
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q ε : ℝ) (hδ : 0≤δ) (hq : 0≤q) (hε : 0≤ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (s t : ℝ≥0) (hst : s<t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (B M L : ℝ) (hL0 : 0≤L)
    (hBF : ∀ y,‖f y‖≤B) (hMF : ∀ y,‖deriv f y‖≤M)
    (hLip : ∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hGm : Measurable (discountedGenerator X q f))
    (hGi : IntegrableOn (fun ω=>discountedGenerator X q f (KLP2012.riskProcess X x l s ω)) A P)
    (hHJB : ∀ ω∈A, ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f (KLP2012.riskProcess X x l s ω)+r*(1-deriv f (KLP2012.riskProcess X x l s ω))≤0)
    (hSmall : ∀ ω∈A,
      |Real.exp (-q*(↑(t-s):ℝ)) * (∫ ξ,f (KLP2012.riskProcess X x l s ω+X.X (t-s) ξ) ∂P) -
      f (KLP2012.riskProcess X x l s ω) -
      (↑(t-s):ℝ)*discountedGenerator X q f (KLP2012.riskProcess X x l s ω)| ≤ (↑(t-s):ℝ)*ε) :
    let U := KLP2012.riskProcess X x l
    let E (u : ℝ≥0) := Real.exp (-q*(u:ℝ))
    let D := KLP2012.cumulative l
    let h : ℝ := ↑(t-s)
    (∫ ω in A,E t*f (U t ω)-E s*f (U s ω)+E t*(D t ω-D s ω) ∂P)
      ≤ h*ε+δ*h*(∫ ξ,min (2*M) (L*(‖X.X (t-s) ξ‖+δ*h)) ∂P) := by
  intro U E D h
  haveI := X.isProbability
  have hh : 0<h := NNReal.coe_pos.mpr (tsub_pos_of_lt hst)
  have hCo : h=(t:ℝ)-(s:ℝ) := by simp [h,NNReal.coe_sub hst.le]
  have hd (ω : Ω) : 0≤D t ω-D s ω ∧ D t ω-D s ω≤δ*h := by
    rw [hCo]
    exact (KLP2012.Bridges.cumulativeRateRegularity X x δ l hl ω).1 s t hst.le
  have hU (u : ℝ≥0) : Measurable[𝓕 u] (U u) := by
    exact (measurable_const.add (X.adapted u)).sub (hl.2.2 u)
  have hM0 : 0≤M := (norm_nonneg _).trans (hMF 0)
  have hB0 : 0≤B := (norm_nonneg _).trans (hBF 0)
  let J (ω : Ω) := X.X t ω-X.X s ω
  let k (ω : Ω) := D t ω-D s ω
  let m (y : ℝ) := min (2*M) (L*(‖y‖+δ*h))
  have hm : Measurable m := by dsimp only [m]; fun_prop
  have hmB (y : ℝ) : 0 ≤ m y ∧ m y≤2*M :=
    ⟨le_min (by positivity) (mul_nonneg hL0 (by positivity)),min_le_left _ _⟩
  have hJm : Measurable J := ((X.adapted t).mono (𝓕.le t) le_rfl).sub ((X.adapted s).mono (𝓕.le s) le_rfl)
  have hkm : Measurable k := ((hl.2.2 t).mono (𝓕.le t) le_rfl).sub ((hl.2.2 s).mono (𝓕.le s) le_rfl)
  have hEq (ω : Ω) : U s ω+J ω-k ω=U t ω := by dsimp [U,J,k,D,KLP2012.riskProcess]; ring
  have hE0 (v : ℝ≥0) : 0≤E v := Real.exp_nonneg _
  have hE1 (v : ℝ≥0) : E v≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) v.2)
  have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr hst.le) (neg_nonpos.mpr hq))
  have hInt (z : Ω → ℝ) (hz : Measurable z) : Integrable (fun ω=>f (z ω)) P :=
    (integrable_const B).mono' (hf.continuous.measurable.comp hz).aestronglyMeasurable (ae_of_all _ (fun ω=>hBF _))
  have hzM := (hU s).mono (𝓕.le s) le_rfl
  have htM := (hU t).mono (𝓕.le t) le_rfl
  have hKI : Integrable k P := (integrable_const (δ*h)).mono' hkm.aestronglyMeasurable
    (ae_of_all _ (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hd ω).1]; exact (hd ω).2))
  have hI (g : Ω → ℝ) (hg : Measurable g) (H : ∀ ω,0≤g ω ∧ g ω≤2*M) : Integrable g P :=
    (integrable_const _).mono' hg.aestronglyMeasurable
      (ae_of_all _ (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (H ω).1]; exact (H ω).2))
  have hMI : Integrable (fun ω=>m (J ω)) P := hI _ (hm.comp hJm) (fun ω=>hmB _)
  have hSB := KLP2012.Bridges.sourceCellBandBound X s t hst.le q ε hq hε (U s) (hU s) A hA f
    (discountedGenerator X q f) hf.continuous.measurable B hBF hGi hSmall
  have hR (ω : Ω) : ‖f (U s ω+J ω-k ω)-f (U s ω+J ω)+k ω*deriv f (U s ω)‖≤
      k ω*min (2*M) (L*(‖J ω‖+k ω)) :=
    KLP2012.Bridges.controlledStepRemainder f hf M L hMF hLip hL0 (U s ω) (J ω) (k ω) (hd ω).1
  have hV : IntegrableOn (fun ω=>E t*f (U s ω+J ω-k ω)-E s*f (U s ω)+E t*k ω) A P := by
    simp_rw [hEq]
    exact ((((hInt (U t) htM).const_mul (E t)).sub ((hInt (U s) hzM).const_mul (E s))).add (hKI.const_mul _)).restrict
  have hR' : IntegrableOn (fun ω=>E t*(δ*h)*m (J ω)) A P := (hMI.const_mul _).restrict
  have ho := KLP2012.Bridges.controlledHJBOneCell P f hf M L hMF hLip hL0 (U s) J k A (𝓕.le s A hA)
      h (h*ε) δ (E s) (E t) hh hδ hd (hE0 s) (hE0 t) hE
      (discountedGenerator X q f) hHJB hR (hGi.const_mul _)
      (((hInt _ (hzM.add hJm)).const_mul (E t)).sub ((hInt _ hzM).const_mul (E s))).restrict
      hV hR' hSB
  simp_rw [hEq] at ho
  refine ho.trans (add_le_add le_rfl ?_)
  have hMI' : Integrable (fun ω=>(δ*h)*m (J ω)) P := hMI.const_mul _
  have hcomp : (∫ ω in A,E t*(δ*h)*m (J ω) ∂P) ≤ ∫ ω,(δ*h)*m (J ω) ∂P := by
    have hp (ω : Ω) : 0≤(δ*h)*m (J ω) := mul_nonneg (by positivity) (hmB _).1
    have he (ω : Ω) : E t*(δ*h)*m (J ω)≤(δ*h)*m (J ω) := by
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hE1 t) (hp ω)
    exact (integral_mono hR' hMI'.restrict he).trans (setIntegral_le_integral hMI' (ae_of_all _ hp))
  change (∫ ω in A,E t*(δ*h)*m (J ω) ∂P)≤δ*h*(∫ ξ,m (X.X (t-s) ξ) ∂P)
  have hLaw : (∫ ω,m (J ω) ∂P)=∫ ω,m (X.X (t-s) ω) ∂P :=
    ((X.stationaryIncrements s t hst.le).comp hm).integral_eq
  have hRight : (∫ ω,(δ*h)*m (J ω) ∂P) = δ*h*(∫ ω,m (J ω) ∂P) := integral_const_mul _ _
  exact hcomp.trans_eq (hRight.trans (congrArg (fun z=>δ*h*z) hLaw))
