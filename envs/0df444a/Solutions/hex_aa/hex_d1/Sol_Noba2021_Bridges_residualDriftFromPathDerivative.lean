-- Prove2me | solution 1 for Noba2021.Bridges.residualDriftFromPathDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:59.561056+00:00
-- url     : https://prove2.me/submissions/7df91356-82e3-4da2-a62c-95b9c2c83fcf

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ × Ω → ℝ) (hm : Measurable X) (d b : ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 1),
      HasDerivAt (fun t => X (t,ω)) d s)
    (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (hT : Tendsto t atTop (𝓝 0))
    (hLaw : ∀ s∈Ioo (0:ℝ) 1, ∀ n,
      P.map (fun ω => (X (s+t n,ω)-X (s,ω))/t n)
        =P.map (fun ω => X (t n,ω)/t n))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ n, (μ n : Measure ℝ)=P.map (fun ω => X (t n,ω)/t n))
    (ζ : ProbabilityMeasure ℝ) (hζ : (ζ:Measure ℝ)=Measure.dirac b)
    (hLim : Tendsto μ atTop (𝓝 ζ)) :
    d=b := by
  let f (n : ℕ) (p : ℝ × Ω) := (X (p.1+t n,p.2)-X p)/t n
  let H : Set (ℝ × Ω) := {p | Tendsto (fun n => f n p) atTop (𝓝 d)}
  have hf (n : ℕ) : Measurable (f n) :=
    ((hm.comp ((measurable_fst.add_const _).prodMk measurable_snd)).sub hm).div_const _
  have hH : MeasurableSet H := by
    exact measurableSet_tendsto (𝓝 d) hf
  have ha : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo 0 1)).prod P, p∈H := by
    apply (Measure.ae_prod_iff_ae_ae hH).mpr
    apply (Measure.ae_ae_comm hH).mpr
    filter_upwards [hD] with ω ho
    filter_upwards [ho] with s hd
    have hh := (hasDerivAt_iff_tendsto_slope.mp hd)
    have hTs : Tendsto (fun n => s+t n) atTop (𝓝[≠] s) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall (fun n => by simp; linarith [ht n])⟩
      simpa only [add_zero] using hT.const_add s
    have hh' := hh.comp hTs
    simpa [H,f,Function.comp_def,slope_fun_def_field] using hh'
  obtain ⟨s,hs,hsD⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by norm_num [Real.volume_Ioo] : (volume : Measure ℝ) (Ioo 0 1)≠0)
    ((Measure.ae_prod_iff_ae_ae hH).mp ha)
  have hB (ξ : ℝ) : Tendsto (fun n => charFun (μ n : Measure ℝ) ξ) atTop
      (𝓝 (charFun (Measure.dirac d) ξ)) := by
    have hM (n : ℕ) : Measurable (fun ω => f n (s,ω)) :=
      (hf n).comp (measurable_const.prodMk measurable_id)
    have he (n : ℕ) : charFun (μ n : Measure ℝ) ξ =
        ∫ ω, Complex.exp (Complex.I*((ξ*f n (s,ω):ℝ):ℂ)) ∂P := by
      rw [hμ n,← hLaw s hs n,charFun_apply_real,integral_map (hM n).aemeasurable (by fun_prop)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by congr 1; push_cast; ring_nf)
    rw [charFun_dirac]
    simp_rw [he]
    have hC : Continuous (fun x : ℝ => Complex.exp (Complex.I*((ξ*x:ℝ):ℂ))) := by fun_prop
    have hC' : ∀ᵐ ω ∂P, Tendsto (fun n => Complex.exp (Complex.I*((ξ*f n (s,ω):ℝ):ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I*((ξ*d:ℝ):ℂ)))) :=
      hsD.mono (fun _ hw => hC.continuousAt.tendsto.comp hw)
    have hMeas (n : ℕ) : AEStronglyMeasurable
        (fun ω => Complex.exp (Complex.I*((ξ*f n (s,ω):ℝ):ℂ))) P :=
      (hC.measurable.comp (hM n)).aestronglyMeasurable
    have hh := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ)) hMeas
      (integrable_const _) (fun n => Eventually.of_forall (fun ω => by simp [Complex.norm_exp])) hC'
    have hD' : Complex.exp (Complex.I*((ξ*d:ℝ):ℂ))=Complex.exp ((↑(ξ*d):ℂ)*Complex.I) := by rw [mul_comm]
    simpa only [integral_const,probReal_univ,one_smul,hD',Real.inner_apply,mul_comm d ξ] using hh
  have hDir : (Measure.dirac d : Measure ℝ)=Measure.dirac b := by
    apply Measure.ext_of_charFun
    funext ξ
    have H := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hLim ξ
    change Tendsto (fun n => charFun (μ n : Measure ℝ) ξ) atTop (𝓝 (charFun (ζ:Measure ℝ) ξ)) at H
    rw [hζ] at H
    exact tendsto_nhds_unique (hB ξ) H
  have hh := congrArg (fun m : Measure ℝ => m {d}) hDir
  simp only [Measure.dirac_apply' _ (measurableSet_singleton d),mem_singleton_iff,if_pos rfl] at hh
  by_contra hb
  have hb' : b≠d := fun he => hb he.symm
  simp [Pi.single_apply,hb'] at hh
