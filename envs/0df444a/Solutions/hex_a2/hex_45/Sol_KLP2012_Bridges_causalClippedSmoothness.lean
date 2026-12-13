-- Prove2me | solution 1 for KLP2012.Bridges.causalClippedSmoothness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:52:40.52619+00:00
-- url     : https://prove2.me/submissions/9ae83195-5ad8-46c8-b173-08a871dbeb8b

import Mathlib
import Theorems.hex_a8.hex_91.Thm_KLP2012_Bridges_causalZeroExtendedDerivative
import Theorems.hex_e2.hex_cd.Thm_KLP2012_Bridges_positiveCausalConvolutionFlip
import Theorems.hex_e8.hex_d9.Thm_RefractedLevy2010_Bridges_localSignedCausalConvolution
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (V f : ℝ → ℝ) (a : ℝ) (ha : 0<a)
    (hV : Monotone V) (hV0 : ∀ x<0,V x=0) (hVn : ∀ x,0≤V x)
    (hVc : ContinuousOn V (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi (-a))) (hf0 : f 0=0) :
    let J (x : ℝ) := ∫ y in Ioi (0:ℝ),V y*f (max (x-y) 0)
    ContDiff ℝ 1 J ∧ (V 0=0 → ContDiff ℝ 2 J) := by
  intro J
  let G (z : ℝ) := f (max z 0)
  let D (z : ℝ) := if 0<z then deriv f z else 0
  let f₁ := deriv f
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hGa : ContDiffOn ℝ 1 f (Ioi (-a)) := hf.of_le (by decide)
  have hF₁ := hf.deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
  have hClipLip (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ioi (-a))) (R : ℝ) (hR : 0<R) :
      ∃ C : ℝ≥0,LipschitzOnWith C (fun z=>g (max z 0)) (Iic R) := by
    have h := hg.mono (show Icc (0:ℝ) R ⊆ Ioi (-a) from fun _ hx=>(neg_neg_of_pos ha).trans_le hx.1)
    obtain ⟨C,hC⟩ := h.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
    refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    have H := hC.dist_le_mul (x:=max x 0) (y:=max y 0) ⟨le_max_right _ _,max_le hx hR.le⟩
      ⟨le_max_right _ _,max_le hy hR.le⟩
    simp only [Real.dist_eq] at H ⊢
    exact H.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) C.2)
  have hCL (g : ℝ → ℝ) (hg : ContinuousOn g (Ioi (-a))) : Continuous (fun z=>g (max z 0)) :=
    hg.comp_continuous (continuous_id.max continuous_const)
      (fun z=>(neg_neg_of_pos ha).trans_le (le_max_right z 0))
  have hDloc (g : ℝ → ℝ) (hg : ContinuousOn g (Ioi (-a))) (R : ℝ) (_ : 0≤R) :
      IntegrableOn (fun z=>if 0<z then g z else 0) (Ioc 0 R) := by
    refine ((hg.mono (fun z (hz : z∈Icc (0:ℝ) R)=>(neg_neg_of_pos ha).trans_le hz.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
    exact (if_pos hz.1).symm
  have hMeD : Measurable D := (measurable_deriv f).ite measurableSet_Ioi measurable_const
  have hGd (t : ℝ) (ht : 0<t) : HasDerivAt G (D t) t := by
    have H := ((hGa.differentiableOn (by decide) t ((neg_neg_of_pos ha).trans ht)).differentiableAt
      (Ioi_mem_nhds ((neg_neg_of_pos ha).trans ht))).hasDerivAt
    rw [show D t=deriv f t from if_pos ht]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp [G,max_eq_left (mem_Ioi.mp hy).le]
  have hJd (x : ℝ) : HasDerivAt J (∫ y,D y*V (x-y) ∂μ) x := by
    have hh := KLP2012.Bridges.causalZeroExtendedDerivative V G D hV.measurable hVn
      (hV.monotoneOn _) (hCL f hf.continuousOn).measurable hMeD
      (fun y hy=>by simp [G,max_eq_right hy,hf0]) (fun y hy=>if_neg (not_lt.mpr hy.le))
      (hClipLip f hGa) hGd x
    have e (z : ℝ) : (∫ y,V y*D (z-y) ∂μ)=∫ y,D y*V (z-y) ∂μ := by
      exact KLP2012.Bridges.positiveCausalConvolutionFlip V D hV0
        (fun y hy=>if_neg (not_lt.mpr hy.le)) z
    exact e x ▸ hh
  obtain ⟨iD,hCD⟩ := RefractedLevy2010.Bridges.localSignedCausalConvolution D V hMeD
    (hDloc f₁ hF₁.continuousOn) hVc hV0 (hV.monotoneOn _) hVn
  have Ed : deriv J=fun x=>∫ y,D y*V (x-y) ∂μ := funext fun x=>(hJd x).deriv
  have hDiff : Differentiable ℝ J := fun x=>(hJd x).differentiableAt
  have hC1 : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr ⟨hDiff,Ed.symm ▸ hCD⟩
  refine ⟨hC1,?_⟩
  intro hZero
  have hVle : ContinuousOn V (Iic 0) := continuousOn_const.congr (fun z hz=>by
    rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl|h
    · exact hZero
    · exact hV0 z h)
  have hVg : Continuous V := continuousOn_univ.mp (by
    simpa only [Iic_union_Ici] using (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici).2 ⟨hVle,hVc⟩)
  let a₀ := f₁ 0
  let G₁ (z : ℝ) := f₁ (max z 0)-a₀
  let D₂ (z : ℝ) := if 0<z then deriv f₁ z else 0
  let L (z : ℝ) := ∫ y in Ioi (0:ℝ),V y*G₁ (z-y)
  let P (z : ℝ) := ∫ y in (0:ℝ)..z,V y
  have hG₁m : Measurable G₁ := ((hCL f₁ hF₁.continuousOn).sub continuous_const).measurable
  have hD₂m : Measurable D₂ := (measurable_deriv f₁).ite measurableSet_Ioi measurable_const
  have hG₁0 (z : ℝ) (hz : z≤0) : G₁ z=0 := by simp [G₁,a₀,max_eq_right hz]
  have hG₁Lip (R : ℝ) (hR : 0<R) : ∃ C : ℝ≥0,LipschitzOnWith C G₁ (Iic R) := by
    obtain ⟨C,hC⟩ := hClipLip f₁ hF₁ R hR
    refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    dsimp only [G₁]
    rw [dist_sub_right]
    exact (lipschitzOnWith_iff_dist_le_mul.mp hC) x hx y hy
  have hG₁d (t : ℝ) (ht : 0<t) : HasDerivAt G₁ (D₂ t) t := by
    rw [show D₂ t=deriv f₁ t from if_pos ht]
    have H := ((hF₁.differentiableOn (by decide) t ((neg_neg_of_pos ha).trans ht)).differentiableAt
      (Ioi_mem_nhds ((neg_neg_of_pos ha).trans ht))).hasDerivAt
    refine (H.sub_const a₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp [G₁,f₁,max_eq_left (mem_Ioi.mp hy).le]
  have hLd (x : ℝ) : HasDerivAt L (∫ y,D₂ y*V (x-y) ∂μ) x := by
    have e := KLP2012.Bridges.positiveCausalConvolutionFlip V D₂ hV0
      (fun y hy=>if_neg (not_lt.mpr hy.le)) x
    rw [← e]
    exact KLP2012.Bridges.causalZeroExtendedDerivative V G₁ D₂ hV.measurable hVn (hV.monotoneOn _)
      hG₁m hD₂m hG₁0 (fun y hy=>if_neg (not_lt.mpr hy.le)) hG₁Lip hG₁d x
  have hPd (x : ℝ) : HasDerivAt P (V x) x :=
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable (a:=0) (b:=x))
      hV.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hVg.continuousAt
  have hDD (x : ℝ) : D x=G₁ x+(Ioi 0).indicator (fun _=>a₀) x := by
    by_cases hx : 0<x
    · simp [D,G₁,a₀,f₁,hx,max_eq_left hx.le]
    · simp [D,G₁,a₀,hx,max_eq_right (le_of_not_gt hx)]
  have hDread (x : ℝ) : deriv J x = L x+a₀*P x := by
    rw [Ed]
    change (∫ y in Ioi (0:ℝ),D y*V (x-y))=_
    rw [← KLP2012.Bridges.positiveCausalConvolutionFlip V D hV0 (fun y hy=>if_neg (not_lt.mpr hy.le)) x]
    have hStep : Integrable (fun y=>V y*(Ioi 0).indicator (fun _=>a₀) (x-y)) μ := by
      let S := Iio x
      have eq : (fun y=>V y*(Ioi 0).indicator (fun _=>a₀) (x-y))=
          S.indicator (fun y=>a₀*V y) := by
        funext y; by_cases hy : y<x <;> simp [S,sub_pos,hy,mul_comm]
      rw [eq,integrable_indicator_iff measurableSet_Iio,IntegrableOn,Measure.restrict_restrict measurableSet_Iio]
      by_cases hx : 0≤x
      · have HH : IntegrableOn V (Ioc (0:ℝ) x) := (hV.intervalIntegrable (a:=0) (b:=x)).1
        have HH' : IntegrableOn (fun y=>a₀*V y) (Ioc (0:ℝ) x) := HH.const_mul a₀
        exact HH'.mono_set (fun y hy=>⟨hy.2,(mem_Iio.mp hy.1).le⟩)
      · have E : Iio x∩Ioi (0:ℝ)=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz; linarith [mem_Iio.mp hz.1,mem_Ioi.mp hz.2]
        simp [E]
    have hI : Integrable (fun y=>V y*G₁ (x-y)) μ := by
      let R := max x 0
      have hCG : Continuous G₁ := (hCL f₁ hF₁.continuousOn).sub continuous_const
      have hcont : ContinuousOn (fun y => V y*G₁ (x-y)) (Icc 0 R) :=
        (hVc.mono Icc_subset_Ici_self).mul (hCG.comp (continuous_const.sub continuous_id)).continuousOn
      have hIR : IntegrableOn (fun y=>V y*G₁ (x-y)) (Ioc 0 R) :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hII := ((integrable_indicator_iff measurableSet_Ioc).2 hIR).restrict (s:=Ioi 0)
      apply hII.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      by_cases hyR : y≤R
      · exact indicator_of_mem (show y∈Ioc 0 R from ⟨hy,hyR⟩) _
      · have hxY : x-y≤0 := sub_nonpos.mpr ((le_max_left x 0).trans (le_of_not_ge hyR))
        rw [indicator_of_notMem (show y∉Ioc 0 R from fun hh=>hyR hh.2),hG₁0 _ hxY,mul_zero]
    simp_rw [hDD,mul_add]
    rw [integral_add hI hStep]
    congr 1
    have eq : (fun y=>V y*(Ioi 0).indicator (fun _=>a₀) (x-y))=
        (Iio x).indicator (fun y=>a₀*V y) := by
      funext y; by_cases hy : y<x <;> simp [sub_pos,hy,mul_comm]
    rw [eq,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,integral_const_mul]
    congr 1
    by_cases hx : 0≤x
    · have E : Iio x∩Ioi (0:ℝ)=Ioo 0 x := by ext z; simp [and_comm]
      rw [E,← integral_Ioc_eq_integral_Ioo,show P x=(∫ y in Ioc (0:ℝ) x,V y) from intervalIntegral.integral_of_le hx]
    · have E : Iio x∩Ioi (0:ℝ)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz; linarith [mem_Iio.mp hz.1,mem_Ioi.mp hz.2]
      simp only [E,Measure.restrict_empty,integral_zero_measure]
      symm
      rw [show P x=∫ y in (0:ℝ)..x,V y from rfl,intervalIntegral.integral_of_ge (le_of_not_ge hx),neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with y hy
      rcases eq_or_lt_of_le hy.2 with rfl|hlt
      · exact hZero
      · exact hV0 y hlt
  have hDder (t : ℝ) :
      HasDerivAt (deriv J) ((∫ y,D₂ y*V (t-y) ∂μ)+a₀*V t) t := by
    exact ((hLd t).add ((hPd t).const_mul a₀)).congr_of_eventuallyEq (Eventually.of_forall hDread)
  have h₂ : Continuous (deriv (deriv J)) := by
    have iD₂ (R : ℝ) (hR : 0≤R) :
        IntegrableOn D₂ (Ioc 0 R) :=
      hDloc (deriv f₁) (hF₁.continuousOn_deriv_of_isOpen isOpen_Ioi (by decide)) R hR
    have hc₂ := (RefractedLevy2010.Bridges.localSignedCausalConvolution D₂ V hD₂m iD₂
      hVc hV0 (hV.monotoneOn _) hVn).2
    rw [show deriv (deriv J)=fun x=>(∫ y,D₂ y*V (x-y) ∂μ)+a₀*V x from funext fun x=>(hDder x).deriv]
    exact hc₂.add (hVg.const_mul a₀)
  exact contDiff_succ_iff_deriv.mpr ⟨hDiff,by simp,contDiff_one_iff_deriv.mpr
    ⟨(fun x=>(hDder x).differentiableAt),h₂⟩⟩
