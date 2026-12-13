-- Prove2me | solution 1 for KLP2012.Bridges.zeroThresholdStrictDelayImprovement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:53:27.48611+00:00
-- url     : https://prove2.me/submissions/df960157-b815-4d89-b1c8-1edcf05821ad

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_16.hex_14.Thm_KLP2012_Bridges_constantRateValue
import Theorems.hex_86.hex_02.Thm_KLP2012_Bridges_zeroRateProfileDifferentiable
import Theorems.hex_65.hex_ea.Thm_KLP2012_Bridges_delayedDividendRate
import Theorems.hex_54.hex_18.Thm_KLP2012_Bridges_levyShortTrialEvent
import Theorems.hex_11.hex_65.Thm_KLP2012_Bridges_pathwiseCapFunctional
import Theorems.hex_b2.hex_01.Thm_KLP2012_Bridges_prefixNonnegativeMeasurable
import Theorems.hex_9c.hex_a5.Thm_KLP2012_Bridges_refractionRightContinuousPassage
import Theorems.hex_28.hex_2b.Thm_KLP2012_Bridges_switchPolicyPostValue
import Theorems.hex_c7.hex_3e.Thm_KLP2012_Bridges_splitCappedCash
import Theorems.hex_cc.hex_85.Thm_KLP2012_Bridges_dividendDelayStrictGain
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open RefractedLevy2010 (lower)
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ) :
    1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) →
    ∃ l : ℝ≥0 → Ω → ℝ, AdmissibleRate X (315/100) (2059/100) l ∧
      refractionValue Wtilde W (1/10) (2059/100) φ 0 (315/100) <
        strategyValue X (1/10) (315/100) (2059/100) l := by
  intro hGain
  classical
  haveI := X.isProbability
  let q : ℝ := 1/10
  let d : ℝ := 2059/100
  let x : ℝ := 315/100
  let v := refractionValue Wtilde W q d φ 0
  have hq : 0<q := by norm_num [q]
  have hd : 0<d := by norm_num [d]
  have hx : 0<x := by norm_num [x]
  have hS : Standing X d := ⟨hd,fun _=>by dsimp [d]; rw [hc]; norm_num⟩
  have hν : X.ν ≪ volume := by rw [hdensity.2.2]; exact withDensity_absolutelyContinuous _ _
  have hCv := KLP2012.Bridges.zeroRateProfileDifferentiable X hX d q p φ hS hq W Wtilde hW hWt hp hφ hν
  let c : ℝ := (deriv v x-1)/2
  have hder : 1<deriv v x := hGain
  have hc0 : 0<c := by dsimp [c]; linarith
  have hDc := hCv.continuousOn_deriv_of_isOpen isOpen_Ioi (by decide)
  have hn : {y : ℝ | 1+c < deriv v y} ∈ 𝓝 x := by
    apply (hDc.continuousAt (Ioi_mem_nhds hx))
    apply Ioi_mem_nhds
    dsimp [c]
    linarith
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hn
  let η := min x r / 4
  have hη : 0<η := div_pos (lt_min hx hr) (by norm_num)
  have hηx : 2*η < x := calc
    2*η = min x r / 2 := by dsimp only [η]; ring
    _ ≤ x/2 := div_le_div_of_nonneg_right (min_le_left x r) (by norm_num)
    _ < x := half_lt_self hx
  have hηr : 2*η < r := calc
    2*η = min x r / 2 := by dsimp only [η]; ring
    _ ≤ r/2 := div_le_div_of_nonneg_right (min_le_right x r) (by norm_num)
    _ < r := half_lt_self hr
  have hSlope (y : ℝ) (hy : y∈Icc (x-2*η) (x+2*η)) :
      HasDerivAt v (deriv v y) y ∧ 1+c≤deriv v y := by
    obtain ⟨hL,hU⟩ := hy
    have hy0 : y∈Ioi (0:ℝ) := by apply mem_Ioi.mpr; linarith
    refine ⟨((hCv.differentiableOn one_ne_zero y hy0).differentiableAt (Ioi_mem_nhds hy0)).hasDerivAt,?_⟩
    exact (hR (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)).le
  obtain ⟨s,G,hs,hG,hsη,hGpath,hWin⟩ := KLP2012.Bridges.levyShortTrialEvent X c q η d hc0 hη hd
  let l (t : ℝ≥0) (_ : Ω) := if s < t then d else 0
  have ⟨hl,hCum⟩ := KLP2012.Bridges.delayedDividendRate X x d hd.le s
  refine ⟨l,hl,?_⟩
  obtain ⟨F,hFm,hFB,hFMono,hFcash⟩ := KLP2012.Bridges.pathwiseCapFunctional d q hd.le hq
  let u (z : ℝ) := ∫ ω,F (z,fun t=>X.X t ω) ∂P
  have hUm : Measurable u := by
    have m : Measurable (fun ω (t : ℝ≥0)=>X.X t ω) :=
      measurable_pi_lambda _ (fun t=>(X.adapted t).mono (𝓕.le t) le_rfl)
    exact (hFm.comp (measurable_fst.prodMk (m.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν:=P) |>.measurable
  have hUI (z : ℝ) : Integrable (fun ω=>F (z,fun t=>X.X t ω)) P := by
    have m : Measurable (fun ω (t : ℝ≥0)=>X.X t ω) :=
      measurable_pi_lambda _ (fun t=>(X.adapted t).mono (𝓕.le t) le_rfl)
    apply (integrable_const (d/q)).mono' (hFm.comp (measurable_const.prodMk m)).aestronglyMeasurable
    exact ae_of_all _ (fun ω=>by change ‖F (z,fun t=>X.X t ω)‖≤d/q; rw [Real.norm_eq_abs,abs_of_nonneg (hFB _).1]; exact (hFB _).2)
  have hUB (z : ℝ) : 0≤u z ∧ u z≤d/q := ⟨integral_nonneg (fun ω=>(hFB _).1),
    (integral_mono (hUI z) (integrable_const _) (fun ω=>(hFB _).2)).trans_eq (by simp)⟩
  have hUM : Monotone u := fun z y hzy=>integral_mono (hUI z) (hUI y) (fun ω=>hFMono _ hzy)
  have hCapCum (t : ℝ≥0) (ω : Ω) : cumulative (fun (_ : ℝ≥0) (_ : Ω) => d) t ω=d*(t:ℝ) := by
    simp [cumulative,intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have hMean (z : ℝ) (hz : 0≤z) : u z=v z := by
    change u z=refractionValue Wtilde W q d φ 0 z
    rw [←(KLP2012.Bridges.constantRateValue X d q p φ hS hq W Wtilde hW hWt hp hφ z hz).2]
    unfold u strategyValue
    apply integral_congr_ae
    exact ae_of_all _ (fun ω=>by
      dsimp only
      rw [hFcash _ _ (X.rightCont ω)]
      unfold lower KLP2012.ruinTime KLP2012.riskProcess
      simp_rw [hCapCum])
  let U₀ (t : ℝ≥0) (ω : Ω) := x+X.X t ω-d*(t:ℝ)
  let U₁ (t : ℝ≥0) (ω : Ω) := x+X.X t ω-d*max 0 ((t:ℝ)-(s:ℝ))
  have ha₀ : Adapted 𝓕 U₀ := fun t=> (measurable_const.add (X.adapted t)).sub measurable_const
  have ha₁ : Adapted 𝓕 U₁ := fun t=> (measurable_const.add (X.adapted t)).sub measurable_const
  have hR₀ (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun r=>U₀ r ω) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont ω t)).sub
      ((continuous_const.mul NNReal.continuous_coe).continuousWithinAt)
  have hR₁ (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun r=>U₁ r ω) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont ω t)).sub
      ((continuous_const.mul (continuous_const.max (NNReal.continuous_coe.sub continuous_const))).continuousWithinAt)
  let A₀ := {ω : Ω|∀ t : ℝ≥0, 0 < t → t ≤ s → 0 ≤ U₀ t ω}
  let A₁ := {ω : Ω|∀ t : ℝ≥0, 0 < t → t ≤ s → 0 ≤ U₁ t ω}
  have hA₀ : MeasurableSet[𝓕 s] A₀ := KLP2012.Bridges.prefixNonnegativeMeasurable U₀ ha₀ hR₀ s hs
  have hA₁ : MeasurableSet[𝓕 s] A₁ := KLP2012.Bridges.prefixNonnegativeMeasurable U₁ ha₁ hR₁ s hs
  have hTail₀ (ω : Ω) (t : ℝ≥0) : U₀ (s+t) ω=U₀ s ω+(X.X (s+t) ω-X.X s ω)-d*(t:ℝ) := by
    dsimp only [U₀]; push_cast; ring
  have hTail₁ (ω : Ω) (t : ℝ≥0) : U₁ (s+t) ω=U₁ s ω+(X.X (s+t) ω-X.X s ω)-d*(t:ℝ) := by
    dsimp only [U₁]; push_cast
    rw [add_sub_cancel_left,sub_self,max_eq_right (show 0≤(t:ℝ) from t.2),max_self,mul_zero,sub_zero]
    ring
  have hTm (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
      (hR : ∀ ω t, ContinuousWithinAt (fun r=>U r ω) (Ici t) t) :
      Measurable (lower U 0) := by
    have h := (KLP2012.Bridges.refractionRightContinuousPassage 𝓕.rightCont U
      (fun t=>(hA t).mono (𝓕.le_rightCont t) le_rfl) hR 0).2
    apply measurable_of_Ioi
    intro z
    by_cases hz : z=⊤
    · simp [hz]
    · lift z to ℝ≥0 using hz with t ht
      exact 𝓕.rightCont.le t _ (h.measurableSet_gt t)
  let C (ω : Ω) := ∫ t in {t : ℝ | 0≤t ∧ t≤(s:ℝ) ∧ ENNReal.ofReal t<lower U₀ 0 ω},Real.exp (-q*t)*d
  let E := A₀.indicator (fun ω=>Real.exp (-q*(s:ℝ))*u (U₀ s ω))
  let D := A₁.indicator (fun ω=>Real.exp (-q*(s:ℝ))*u (U₁ s ω))
  have ⟨hCI,heI,hCost,hCash₀,_⟩ := KLP2012.Bridges.splitCappedCash P q d hq hd.le s (lower U₀ 0) (hTm U₀ ha₀ hR₀)
  have ⟨_,hdI,_,_,hCash₁⟩ := KLP2012.Bridges.splitCappedCash P q d hq hd.le s (lower U₁ 0) (hTm U₁ ha₁ hR₁)
  have hInt (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      Integrable (A.indicator (fun ω=>Real.exp (-q*(s:ℝ))*u (U s ω))) P := by
    apply (integrable_indicator_iff (𝓕.le s _ hA)).2
    refine ((integrable_const (d/q)).mono' (hUm.comp ((hU s).mono (𝓕.le s) le_rfl)).aestronglyMeasurable ?_).const_mul _ |>.integrableOn
    exact ae_of_all _ (fun ω=>by change ‖u (U s ω)‖≤d/q; rw [Real.norm_eq_abs,abs_of_nonneg (hUB _).1]; exact (hUB _).2)
  have hPost (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
      (hTail : ∀ ω t,U (s+t) ω=U s ω+(X.X (s+t) ω-X.X s ω)-d*(t:ℝ))
      (hS : MeasurableSet[𝓕 s] {ω : Ω | ∀ t : ℝ≥0, 0 < t → t ≤ s → 0 ≤ U t ω}) :
      (∫ ω,∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t<lower U 0 ω},Real.exp (-q*t)*d ∂volume ∂P) =
      ∫ ω,({ω : Ω | ∀ t : ℝ≥0, 0 < t → t ≤ s → 0 ≤ U t ω}).indicator
        (fun ω=>Real.exp (-q*(s:ℝ))*u (U s ω)) ω ∂P := by
    rw [integral_indicator (𝓕.le s _ hS),integral_const_mul]
    exact KLP2012.Bridges.switchPolicyPostValue X U s hs (hA s) q d hd.le hq F hFm hFB u (fun _ _=>rfl) hTail hFcash hS
  have hCmp (t : ℝ≥0) (ω : Ω) : U₀ t ω≤U₁ t ω := by
    dsimp only [U₀,U₁]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact max_le t.2 (sub_le_self _ s.2)
  have hMono (ω : Ω) : E ω≤D ω := by
    by_cases H : ω∈A₀
    · have hA : ω∈A₁ := fun t ht hts=>(H t ht hts).trans (hCmp t ω)
      unfold E D
      rw [indicator_of_mem H,indicator_of_mem hA]
      exact mul_le_mul_of_nonneg_left (hUM (hCmp s ω)) (Real.exp_nonneg _)
    · unfold E D
      rw [indicator_of_notMem H]
      exact indicator_nonneg (fun w _=>mul_nonneg (Real.exp_nonneg _) (hUB _).1) _
  have hs0 (ω : Ω) : U₁ s ω=x+X.X s ω := by simp [U₁]
  have hGood (ω : Ω) (hω : ω∈G) :
      x+X.X s ω-d*(s:ℝ)∈Icc (x-2*η) (x+2*η) ∧
      x+X.X s ω∈Icc (x-2*η) (x+2*η) ∧
      D ω-E ω=Real.exp (-q*(s:ℝ))*(v (x+X.X s ω)-v (x+X.X s ω-d*(s:ℝ))) := by
    have hBand (t : ℝ≥0) (ht : t ≤ s) :
        U₀ t ω∈Icc (x-2*η) (x+2*η) ∧ U₁ t ω∈Icc (x-2*η) (x+2*η) := by
      have hX' := abs_le.mp (by simpa [Real.norm_eq_abs] using hGpath ω hω t ht)
      have hD' := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hd.le
      have hDt : 0 ≤ d*(t:ℝ) := mul_nonneg hd.le t.2
      have hZ : max 0 ((t:ℝ)-(s:ℝ))=0 := max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr ht))
      dsimp only [U₀,U₁]
      rw [hZ,mul_zero,sub_zero]
      exact ⟨⟨by linarith only [hX'.1,hD',hsη,hη],by linarith only [hX'.2,hη,hDt]⟩,⟨by linarith only [hX'.1,hD',hsη,hη],by linarith only [hX'.2,hη,hDt]⟩⟩
    have H₀ : ω∈A₀ := fun t _ ht=> (by linarith only [hηx] : 0≤x-2*η).trans (hBand t ht).1.1
    have H₁ : ω∈A₁ := fun t hp ht=> (H₀ t hp ht).trans (hCmp t ω)
    refine ⟨(hBand s le_rfl).1,by simpa only [hs0 ω] using (hBand s le_rfl).2,?_⟩
    unfold E D
    rw [indicator_of_mem H₀,indicator_of_mem H₁,hMean _ (H₀ s hs le_rfl),
      hMean _ (H₁ s hs le_rfl),←mul_sub,hs0 ω]
  have hBetter := KLP2012.Bridges.dividendDelayStrictGain P v (fun ω=>x+X.X s ω) (x-2*η) (x+2*η) c hc0
    hSlope q d (s:ℝ) hd (NNReal.coe_pos.mpr hs) C D E G (𝓕.le s _ hG) hWin
    hCI (hInt U₁ ha₁ A₁ hA₁) (hInt U₀ ha₀ A₀ hA₀) hCost hMono hGood
  change v x < strategyValue X q x d l
  have hLC : (∫ ω,C ω ∂P)+(∫ ω,E ω ∂P)=v x := by
    rw [←hPost U₀ ha₀ hTail₀ hA₀,←integral_add hCI heI]
    simp_rw [←hCash₀]
    have hv := (KLP2012.Bridges.constantRateValue X d q p φ hS hq W Wtilde hW hWt hp hφ x hx.le).2
    unfold strategyValue at hv
    have he (ω : Ω) : KLP2012.ruinTime X x (fun _ _=>d) ω=lower U₀ 0 ω := by
      simp only [KLP2012.ruinTime,KLP2012.riskProcess,hCapCum,lower,U₀]
    simpa only [he] using hv
  have hLD : (∫ ω,D ω ∂P)=strategyValue X q x d l := by
    rw [←hPost U₁ ha₁ hTail₁ hA₁]
    unfold strategyValue
    have hAccum (t : ℝ≥0) (ω : Ω) : cumulative l t ω=d*max 0 ((t:ℝ)-(s:ℝ)) := hCum t ω
    have he (ω : Ω) : KLP2012.ruinTime X x l ω=lower U₁ 0 ω := by
      simp only [KLP2012.ruinTime,KLP2012.riskProcess,hAccum,lower,U₁]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω=>by dsimp only; rw [he]; exact (hCash₁ ω).symm)
  rwa [hLC,hLD] at hBetter
