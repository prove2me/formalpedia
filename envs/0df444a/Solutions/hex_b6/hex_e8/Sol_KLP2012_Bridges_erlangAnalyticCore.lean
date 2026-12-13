-- Prove2me | solution 1 for KLP2012.Bridges.erlangAnalyticCore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:56.753756+00:00
-- url     : https://prove2.me/submissions/ada49d92-23fd-40c7-a9f7-394ef576f8ad

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_fe.hex_e9.Thm_KLP2012_Bridges_erlangCubicRoots
import Theorems.hex_82.hex_f0.Thm_KLP2012_Bridges_erlangCubicFactor
import Theorems.hex_f3.hex_5d.Thm_KLP2012_Bridges_erlangScaleReadback
import Theorems.hex_4b.hex_d9.Thm_KLP2012_Bridges_erlangExponentialJets
import Theorems.hex_2d.hex_4f.Thm_KLP2012_Bridges_erlangCoefficientBounds
import Theorems.hex_cd.hex_88.Thm_KLP2012_Bridges_erlangNumericCriteria
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
open MeasureTheory Set Filter AvramDividend.Classical KLP2012 Kyprianou.Ch08
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem rational_factor (c θ : ℝ) (h : 1+θ≠0) :
    c*θ-10*(1-((1+θ)⁻¹)^2)-1/10 =
      ((c*θ-101/10)*(1+θ)^2+10)/(1+θ)^2 := by
  field_simp
  ring

-- The three sign-bracketed roots are imported as finite certificates; the signed scale is recovered from its Laplace transform.
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hc : X.drift = 2067/100) (W V : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hV : IsScale (fun θ=>X.ψ θ-(2059/100)*θ) (1/10) V)
    (hψ : ∀ θ≥(0:ℝ), X.ψ θ=(2067/100)*θ-10*(1-((1+θ)⁻¹)^2))
    (p₀ φ : ℝ) (hp₀ : IsRoot X.ψ (1/10) p₀)
    (hφ : IsRoot (fun θ=>X.ψ θ-(2059/100)*θ) (1/10) φ) :
    ContDiffOn ℝ 2 W (Ioi 0) ∧ (∀ x>0, 0 < iteratedDeriv 2 W x) ∧
    (1 < deriv (refractionValue V W (1/10) (2059/100) φ 0) (315/100)) := by
  obtain ⟨⟨a,ha,b,hb,p,hp,haP,hbP,hpP⟩,⟨α,hα,β,hβ,r,hr,hαP,hβP,hrP⟩⟩ :=
    KLP2012.Bridges.erlangCubicRoots
  have hab : a<b := by linarith [ha.2,hb.1]
  have hbp : b<p := by linarith [hb.2,hp.1]
  have hp0 : 0<p := by linarith [hp.1]
  have hαβ : α<β := by linarith [hα.2,hβ.1]
  have hβr : β<r := by linarith [hβ.2,hr.1]
  have hr0 : 0<r := by linarith [hr.1]
  have hδ : Standing X (2059/100) := ⟨by norm_num,fun _=>by rw [hc]; norm_num⟩
  have hq : (0:ℝ)<1/10 := by norm_num
  obtain ⟨B,hB,hTail⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X (2059/100) (1/10) hδ hq.le
  let T := max B (max p r)
  have hTθ (θ : ℝ) (hθ : T<θ) : B≤θ := (le_max_left _ _).trans hθ.le
  have hθ0 (θ : ℝ) (hθ : T<θ) : 0≤θ := zero_le_one.trans (hB.trans (hTθ θ hθ))
  let A (c a b p : ℝ) := (1+a)^2/(c*(a-b)*(a-p))
  let D (c a b p : ℝ) := (1+b)^2/(c*(b-a)*(b-p))
  let E (c a b p : ℝ) := (1+p)^2/(c*(p-a)*(p-b))
  have hWread : ∀ x>0,W x=A (2067/100) a b p*Real.exp (a*x)+D (2067/100) a b p*Real.exp (b*x)+
      E (2067/100) a b p*Real.exp (p*x) := by
    apply KLP2012.Bridges.erlangScaleReadback (2067/100) a b p T (by norm_num) hab hbp hp0
      ((le_max_left _ _).trans (le_max_right _ _)) haP hbP hpP W (hW.2.2.1.mono Ioi_subset_Ici_self)
    intro θ hθ
    simpa only [neg_mul,hψ θ (hθ0 θ hθ)] using hW.2.2.2.2 θ (hθ0 θ hθ) (hTail θ (hTθ θ hθ)).2
  have hVread : ∀ x>0,V x=A (8/100) α β r*Real.exp (α*x)+D (8/100) α β r*Real.exp (β*x)+
      E (8/100) α β r*Real.exp (r*x) := by
    apply KLP2012.Bridges.erlangScaleReadback (8/100) α β r T (by norm_num) hαβ hβr hr0
      ((le_max_right _ _).trans (le_max_right _ _)) hαP hβP hrP V (hV.2.2.1.mono Ioi_subset_Ici_self)
    intro θ hθ
    have h := hV.2.2.2.2 θ (hθ0 θ hθ) (hTail θ (hTθ θ hθ)).1
    have he : X.ψ θ-(2059/100)*θ-1/10=(8/100)*θ-10*(1-((1+θ)⁻¹)^2)-1/10 := by
      rw [hψ θ (hθ0 θ hθ)]
      ring
    simpa only [he] using h
  have heφ : φ=r := by
    have hφ0 := hφ.1.1
    have hR : X.ψ φ-(2059/100)*φ=1/10 := hφ.1.2
    rw [hψ φ hφ0] at hR
    have hC : (8/100)*φ-10*(1-((1+φ)⁻¹)^2)-1/10=0 := by linarith
    rw [rational_factor _ _ (by linarith),
      KLP2012.Bridges.erlangCubicFactor (8/100) α β r φ
        hαβ.ne (hαβ.trans hβr).ne hβr.ne hαP hβP hrP] at hC
    have h := (div_eq_zero_iff.mp hC).resolve_right (pow_ne_zero _ (by linarith))
    have h' := (mul_eq_zero.mp h).resolve_left (mul_ne_zero
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by linarith [hα.2]))) (sub_ne_zero.mpr (by linarith [hβ.2])))
    exact sub_eq_zero.mp h'
  let W₁ := (1+a)^2*a^2/((2067/100:ℝ)*(b-a)*(p-a))
  let W₂ := (1+b)^2*b^2/((2067/100:ℝ)*(b-a)*(p-b))
  let W₃ := (1+p)^2*p^2/((2067/100:ℝ)*(p-a)*(p-b))
  let Q := (2059/100:ℝ)*(1+α)^2/((8/100:ℝ)*(β-α)*r)
  let R := (2059/100:ℝ)*(1+β)^2/((8/100:ℝ)*(β-α)*r)
  obtain ⟨hW₁,hW₂,hW₃,hQ,hR⟩ := KLP2012.Bridges.erlangCoefficientBounds a b p α β r
    (by norm_num at ha ⊢; exact ha) (by norm_num at hb ⊢; exact hb) (by norm_num at hp ⊢; exact hp)
    (by norm_num at hα ⊢; exact hα) (by norm_num at hβ ⊢; exact hβ) (by norm_num at hr ⊢; exact hr)
  have hu : b-a ∈ Icc (1.4277217:ℝ) 1.4277220 := ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
  have hv : p-b ∈ Icc (0.1151322:ℝ) 0.1151324 := ⟨by linarith [hp.1,hb.2],by linarith [hp.2,hb.1]⟩
  let x₀ : ℝ := 315/100
  obtain ⟨hPos,hGain⟩ := KLP2012.Bridges.erlangNumericCriteria W₁ W₂ W₃ (b-a) (p-b) hW₁ hW₂ hW₃ hu hv
    Q R (α*x₀) (β*x₀) hQ.1 hQ.2 hR (by dsimp [x₀]; linarith [hα.2])
      (by dsimp [x₀]; linarith [hβ.1])
  have w1 : A (2067/100) a b p*a^2=W₁ := by
    dsimp only [A,W₁]
    field_simp [sub_ne_zero.mpr hab.ne,sub_ne_zero.mpr hab.ne',
      sub_ne_zero.mpr (hab.trans hbp).ne,sub_ne_zero.mpr (hab.trans hbp).ne']
    ring
  have w2 : D (2067/100) a b p*b^2= -W₂ := by
    dsimp only [D,W₂]
    field_simp [sub_ne_zero.mpr hab.ne',sub_ne_zero.mpr hbp.ne,sub_ne_zero.mpr hbp.ne']
    ring
  have w3 : E (2067/100) a b p*p^2=W₃ := by
    dsimp only [E,W₃]
    ring
  refine ⟨?_,?_,?_⟩
  · have hS : ContDiff ℝ 2 (fun x : ℝ=>A (2067/100) a b p*Real.exp (a*x)+
        D (2067/100) a b p*Real.exp (b*x)+E (2067/100) a b p*Real.exp (p*x)) := by fun_prop
    exact hS.contDiffOn.congr (fun x hx=>hWread x hx)
  · intro x hx
    rw [(KLP2012.Bridges.erlangExponentialJets W _ _ _ a b p hWread x hx).2,w1,w2,w3]
    have h1 : Real.exp (b*x)*Real.exp (-(b-a)*x)=Real.exp (a*x) := by
      rw [←Real.exp_add]; congr 1; ring
    have h2 : Real.exp (b*x)*Real.exp ((p-b)*x)=Real.exp (p*x) := by
      rw [←Real.exp_add]; congr 1; ring
    have h := mul_pos (Real.exp_pos (b*x)) (hPos x hx.le)
    rw [mul_add,mul_sub,mul_left_comm _ W₁,h1,mul_left_comm _ W₃,h2] at h
    linarith
  · have hx₀ : 0<x₀ := by norm_num [x₀]
    have hP := (Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.1
    have h0 := KLP2012.Bridges.zeroThresholdValueGlobal X (2059/100) (1/10) p₀ φ hδ hq W V hW hV hp₀ hφ
    have hV' := (KLP2012.Bridges.erlangExponentialJets V _ _ _ α β r hVread x₀ hx₀).1
    have hVd : HasDerivAt V (deriv V x₀) x₀ := by
      have hD : V =ᶠ[𝓝 x₀] fun z=>A (8/100) α β r*Real.exp (α*z)+D (8/100) α β r*Real.exp (β*z)+
        E (8/100) α β r*Real.exp (r*z) := by
        filter_upwards [Ioi_mem_nhds hx₀] with z hz
        exact hVread z hz
      have hC : Differentiable ℝ (fun z=>A (8/100) α β r*Real.exp (α*z)+D (8/100) α β r*Real.exp (β*z)+
        E (8/100) α β r*Real.exp (r*z)) := by fun_prop
      exact (hD.differentiableAt_iff.mpr (hC x₀)).hasDerivAt
    have hd : HasDerivAt (refractionValue V W (1/10) (2059/100) φ 0)
        ((2059/100)/φ*deriv V x₀+(-(2059/100))*V x₀) x₀ := by
      rw [h0]
      exact (hVd.const_mul _).add ((hP x₀ hx₀.ne').const_mul _)
    change 1<deriv (refractionValue V W (1/10) (2059/100) φ 0) x₀
    rw [hd.deriv,hV',hVread x₀ hx₀,heφ]
    have e : (2059/100:ℝ)/r*(A (8/100) α β r*α*Real.exp (α*x₀)+D (8/100) α β r*β*Real.exp (β*x₀)+
        E (8/100) α β r*r*Real.exp (r*x₀))+(-(2059/100))*(A (8/100) α β r*Real.exp (α*x₀)+
          D (8/100) α β r*Real.exp (β*x₀)+E (8/100) α β r*Real.exp (r*x₀)) =
        -Q*Real.exp (α*x₀)+R*Real.exp (β*x₀) := by
      dsimp only [A,D,E,Q,R]
      field_simp [hr0.ne',sub_ne_zero.mpr hαβ.ne,sub_ne_zero.mpr hαβ.ne',
        sub_ne_zero.mpr (hαβ.trans hβr).ne,sub_ne_zero.mpr (hαβ.trans hβr).ne',
        sub_ne_zero.mpr hβr.ne,sub_ne_zero.mpr hβr.ne']
      ring
    rw [e]
    exact hGain
