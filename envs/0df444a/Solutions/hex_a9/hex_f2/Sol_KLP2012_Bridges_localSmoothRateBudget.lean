-- Prove2me | solution 1 for KLP2012.Bridges.localSmoothRateBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:20.414642+00:00
-- url     : https://prove2.me/submissions/29d135fd-b83c-40d5-a1b0-fb348c2a18ab

import Mathlib
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fa.hex_02.Thm_KLP2012_Bridges_ceilingGridIndex
import Theorems.hex_73.hex_d3.Thm_KLP2012_Bridges_finiteRateMeshBound
import Theorems.hex_89.hex_8c.Thm_KLP2012_Bridges_discountedMeshPaymentLower
import Theorems.hex_0b.hex_c6.Thm_KLP2012_Bridges_compactSmoothJetBounds
import Theorems.hex_1e.hex_05.Thm_KLP2012_Bridges_levyControlledErrorTendsZero
import Theorems.hex_c6.hex_c9.Thm_KLP2012_Bridges_cumulativeRateRegularity
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (U : ℝ≥0 → Ω → ℝ) (hU : U=KLP2012.riskProcess X x l)
    (hUm : Measurable (Function.uncurry U))
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hT : ∀ ω,θ ω ≤ H) (hAct : ∀ s : ℝ≥0,MeasurableSet[𝓕 s] {ω | s < θ ω})
    (R a B : ℝ) (hR : 0 ≤ R) (ha : 0 < a)
    (hBand : ∀ ω s, s < θ ω → U s ω∈Icc (0:ℝ) R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hcf : HasCompactSupport f)
    (hf0 : ∀ y,0 ≤ f y) (hBF : ∀ y,‖f y‖≤B) (hfZ : ∀ y≤-a,f y=0)
    (hHJB : ∀ y∈Icc (0:ℝ) R, ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f y+r*(1-deriv f y) ≤ 0)
    (hCashI : Integrable (fun ω=>∫ t in (0:ℝ)..(θ ω:ℝ),
      Real.exp (-q*t)*l t.toNNReal ω) P) :
    (∫ ω,∫ t in (0:ℝ)..(θ ω:ℝ),Real.exp (-q*t)*l t.toNNReal ω ∂volume ∂P) ≤ f x := by
  haveI := X.isProbability
  let cash (ω : Ω) := ∫ t in (0:ℝ)..(θ ω:ℝ),Real.exp (-q*t)*l t.toNNReal ω
  obtain ⟨M,L,R',hM,hL,hR',hMF,hLip,hRf⟩ := KLP2012.Bridges.compactSmoothJetBounds f hf hcf R
  have hR'0 := (le_max_left (0:ℝ) R).trans_lt hR'
  have hRs : R < R' := (le_max_right (0:ℝ) R).trans_lt hR'
  let G := discountedGenerator X q f
  have hGCont : ContinuousOn G (Icc (0:ℝ) R) :=
    Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band X q a R ha hR f hf hfZ
  have hGI (s : ℝ≥0) : IntegrableOn (fun ω=>G (U s ω)) {ω | s < θ ω} P := by
    let B' (z : ℝ) := G (max 0 (min R z))
    have hB' : Continuous B' :=
      hGCont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun z=>⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩)
    have hMZ : Measurable (U s) := hUm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hGCont
    have hm : Integrable (fun ω=>B' (U s ω)) P :=
      (integrable_const C).mono' (hB'.measurable.comp hMZ).aestronglyMeasurable
        (ae_of_all _ (fun ω=>hC _ ⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩))
    apply hm.restrict.congr
    filter_upwards [ae_restrict_mem (𝓕.le s _ (hAct s))] with ω hω
    have hc := hBand ω s hω
    simp only [B',min_eq_right hc.2,max_eq_right hc.1]
  have hSuppress (z : ℝ) : f (min z (R'+1))=f z := by
    by_cases h : z ≤ R'+1
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h),hRf _ (by linarith),hRf z (by linarith [lt_of_not_ge h])]
  have hLocal (ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ d : ℝ in 𝓝[>] 0,∀ z∈Icc (0:ℝ) R,
        |Real.exp (-q*d)*(∫ ω,f (z+X.X d.toNNReal ω) ∂P)-f z-d*G z|≤d*ρ := by
    have H' := Noba2018.Periodic.discounted_capped_transition_of_shift X q a R' hq ha hR'0 f hf hfZ ρ hρ
    filter_upwards [H'] with d hd z hz
    simpa only [hSuppress,neg_mul,G] using hd z ⟨hz.1,hz.2.trans hRs.le⟩
  let d (n : ℕ) : ℝ≥0 := H/(n+1:ℕ)
  have hd (n : ℕ) : 0 < d n := div_pos hH (by exact_mod_cast Nat.zero_lt_succ n)
  have hD : Tendsto (fun n=>((d n : ℝ≥0):ℝ)) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [d,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(H:ℝ)) atTop (𝓝 (H:ℝ))).div_atTop hN
  have hd0 : Tendsto d atTop (𝓝 0) := NNReal.tendsto_coe.mp (by simpa only [NNReal.coe_zero] using hD)
  have hDp : Tendsto (fun n=>(d n:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD
      (Eventually.of_forall (fun n=>mem_Ioi.mpr (NNReal.coe_pos.mpr (hd n))))
  let err (t : ℝ≥0) := ∫ ω,min (2*M) (L*(‖X.X t ω‖+δ*(t:ℝ))) ∂P
  have hErr := (KLP2012.Bridges.levyControlledErrorTendsZero X M L δ hM hL hδ).comp hd0
  have main (ρ : ℝ) (hρ : 0 < ρ) : (∫ ω,cash ω ∂P) ≤ f x+(H:ℝ)*ρ := by
    have lim : Tendsto (fun n => Real.exp (q*(d n:ℝ))*(f x+(H:ℝ)*(ρ+δ*err (d n)))) atTop
        (𝓝 (f x+(H:ℝ)*ρ)) := by
      have hExp := (Real.continuous_exp.tendsto (q*0)).comp (hD.const_mul q)
      have hc : Tendsto (fun _ : ℕ=>ρ) atTop (𝓝 ρ) := tendsto_const_nhds
      have H' := hExp.mul ((hc.add (hErr.const_mul δ)).const_mul (H:ℝ) |>.const_add (f x))
      simpa only [err,Function.comp_def,mul_zero,Real.exp_zero,add_zero,one_mul] using H'
    apply ge_of_tendsto lim
    filter_upwards [hDp.eventually (hLocal ρ hρ)] with n hn
    let N := n+1
    let u (i : ℕ) : ℝ≥0 := (i:ℝ≥0)*d n
    have huM : Monotone u := fun i j hij=>mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (d n).2
    have hu0 : u 0=0 := by simp [u]
    have huS (i : ℕ) : u (i+1)=u i+d n := by simp [u,add_mul]
    have huN : u N=H := by
      dsimp [u,d,N]
      field_simp [show ((n+1:ℕ):ℝ≥0)≠0 by exact_mod_cast Nat.succ_ne_zero n]
    obtain ⟨k,hkm,hk,hAct'⟩ := KLP2012.Bridges.ceilingGridIndex u huM N θ hθ (by simpa only [huN] using hT)
    have hA (i : ℕ) (_ : i < N) : MeasurableSet[𝓕 (u i)] {ω | i < k ω} := by
      simpa only [hAct'] using hAct (u i)
    have hSmall (i : ℕ) (_ : i < N) (ω : Ω) (hi : i < k ω) :
        |Real.exp (-q*(d n:ℝ))*(∫ ξ,f (U (u i) ω+X.X (d n) ξ) ∂P) -
        f (U (u i) ω) - (d n:ℝ)*G (U (u i) ω)| ≤ (d n:ℝ)*ρ := by
      have H' := hn (U (u i) ω) (hBand ω (u i) ((hAct' i ω).1 hi))
      simpa only [Real.toNNReal_coe] using H'
    have hGm : Measurable G := by
      unfold G discountedGenerator SpectrallyNegativeLevy.generator SpectrallyNegativeLevy.generatorIntegrand
      haveI : SigmaFinite X.ν :=
        AvramDividend.Classical.avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields X
      have hm : StronglyMeasurable (fun p : ℝ×ℝ=>f (p.1+p.2)-f p.1-deriv f p.1*p.2*(Ioo (-1:ℝ) 1).indicator 1 p.2) := by
        have hfm := hf.continuous.measurable
        have hdm := measurable_deriv f
        exact ((hfm.comp (measurable_fst.add measurable_snd)).sub (hfm.comp measurable_fst) |>.sub
          (((hdm.comp measurable_fst).mul measurable_snd).mul ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd))).stronglyMeasurable
      have hJ := (hm.integral_prod_right' (ν:=X.ν.restrict (Iio 0))).measurable
      have hD := measurable_deriv f
      have hD2 : Measurable (iteratedDeriv 2 f) := by
        rw [iteratedDeriv_succ,iteratedDeriv_one]
        exact measurable_deriv _
      exact (((measurable_const.mul hD2).add (measurable_const.mul hD)).add hJ).sub
        (measurable_const.mul hf.continuous.measurable)
    have hb := KLP2012.Bridges.finiteRateMeshBound X x δ q ρ hδ hq hρ.le l hl f (hf.differentiable (by decide))
      B M L hL hf0 hBF hMF hLip hGm U hU hUm u N (d n) (hd n) hu0 (fun i _=>huS i)
      k hkm hA (fun i _=>by simpa only [hAct'] using hGI (u i))
      (fun i _ ω hi r hr=>hHJB _ (hBand ω (u i) ((hAct' i ω).1 hi)) r hr) hSmall
    let pay (ω : Ω) := ∑ i ∈ Finset.range N,
      (if i < k ω then Real.exp (-q*(u (i+1):ℝ))*(KLP2012.cumulative l (u (i+1)) ω-KLP2012.cumulative l (u i) ω) else 0)
    have hPay (ω : Ω) : cash ω ≤ Real.exp (q*(d n:ℝ))*pay ω := by
      let rate (t : ℝ) := l t.toNNReal ω
      have hrm : Measurable rate := hl.1.comp (measurable_real_toNNReal.prodMk measurable_const)
      have hri (a b : ℝ) : IntervalIntegrable rate volume a b := by
        rw [intervalIntegrable_iff]
        apply (integrableOn_const (C:=δ) (by rw [uIoc]; exact measure_Ioc_lt_top.ne)).mono' hrm.aestronglyMeasurable
        filter_upwards [] with z
        rw [Real.norm_eq_abs,abs_of_nonneg (hl.2.1 _ ω).1]
        exact (hl.2.1 _ ω).2
      have hP := KLP2012.Bridges.discountedMeshPaymentLower rate q (θ ω) (d n) hq (θ ω).2 (d n).2
        (fun z=>(hl.2.1 _ ω).1) hri (fun i=>(u i:ℝ)) (k ω)
        (fun _ _ hij=>NNReal.coe_le_coe.mpr (huM hij)) (by simp [hu0])
        (NNReal.coe_le_coe.mpr (hk ω).2) (fun i _=>by rw [huS i]; push_cast; rw [add_sub_cancel_left])
      have hce (i : ℕ) : (∫ t in (u i:ℝ)..(u (i+1):ℝ),rate t) =
          KLP2012.cumulative l (u (i+1)) ω-KLP2012.cumulative l (u i) ω := by
        have hh := intervalIntegral.integral_add_adjacent_intervals (hri 0 (u i)) (hri (u i) (u (i+1)))
        exact eq_sub_of_add_eq' hh
      simp_rw [hce] at hP
      have e : pay ω=∑ i ∈ Finset.range (k ω),
          Real.exp (-q*(u (i+1):ℝ))*(KLP2012.cumulative l (u (i+1)) ω-KLP2012.cumulative l (u i) ω) :=
        by
          unfold pay
          rw [←Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter,Finset.mem_range]
          exact and_iff_right_of_imp (fun h=>h.trans_le (hk ω).1)
      rwa [e]
    have hPayI : Integrable pay P := by
      apply integrable_finsetSum
      intro i hi
      have he (v : ℝ≥0) : Measurable (KLP2012.cumulative l v) := (hl.2.2 v).mono (𝓕.le v) le_rfl
      have hMe : Measurable (fun ω=>if i < k ω then Real.exp (-q*(u (i+1):ℝ))*(KLP2012.cumulative l (u (i+1)) ω-KLP2012.cumulative l (u i) ω) else 0) :=
        (measurable_const.mul ((he (u (i+1))).sub (he (u i)))).ite
          (measurableSet_lt measurable_const hkm) measurable_const
      apply (integrable_const (δ*(d n:ℝ))).mono' hMe.aestronglyMeasurable
      filter_upwards [] with ω
      split_ifs with H'
      · have hh := (KLP2012.Bridges.cumulativeRateRegularity X x δ l hl ω).1 (u i) (u (i+1)) (huM (Nat.le_succ i))
        rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_nonneg _),
          Real.norm_eq_abs (_-_),abs_of_nonneg hh.1]
        have hE := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (u (i+1)).2)
        have heD : (u (i+1):ℝ)-(u i:ℝ)=(d n:ℝ) := by
          rw [huS i]
          push_cast
          rw [add_sub_cancel_left]
        have hB := hh.2
        rw [heD] at hB
        exact (mul_le_mul hE hB hh.1 zero_le_one).trans_eq (one_mul _)
      · rw [norm_zero]
        exact mul_nonneg hδ (d n).2
    have cmp := integral_mono hCashI (hPayI.const_mul (Real.exp (q*(d n:ℝ)))) hPay
    rw [integral_const_mul] at cmp
    have hU' : (N:ℝ)*(d n:ℝ)=(H:ℝ) := by
      exact_mod_cast (show (N:ℝ≥0)*d n=H from huN)
    have hE : (∫ ω,pay ω ∂P) ≤ f x+(H:ℝ)*(ρ+δ*err (d n)) := by
      have e : (N:ℝ)*((d n:ℝ)*ρ+δ*(d n:ℝ)*err (d n))=(H:ℝ)*(ρ+δ*err (d n)) := by
        rw [←hU']; ring
      simpa only [pay,e,err] using hb
    exact cmp.trans (mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _))
  exact le_of_forall_pos_le_add (fun ρ hρ=>by
    by_cases hh : H=0
    · exact (hH.ne' hh).elim
    · have hHp : 0 < (H:ℝ) := NNReal.coe_pos.mpr hH
      have hh' := main (ρ/(H:ℝ)) (div_pos hρ hHp)
      have e : (H:ℝ)*(ρ/(H:ℝ))=ρ := by field_simp [hHp.ne']
      simpa only [e] using hh')
