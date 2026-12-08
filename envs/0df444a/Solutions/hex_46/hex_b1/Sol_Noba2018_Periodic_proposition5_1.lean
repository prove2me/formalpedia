-- Prove2me | solution 1 for Noba2018.Periodic.proposition5_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:48:19.756366+00:00
-- url     : https://prove2.me/submissions/71626dbb-1390-4d9e-b7d5-deb101e39c63

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_c0.hex_0b.Thm_Noba2018_Periodic_Bridges_two_discount_scale_convolution
import Theorems.hex_7f.hex_a5.Thm_Noba2018_Periodic_profileZeroBarrierC2
import Theorems.hex_86.hex_22.Thm_Noba2018_Periodic_profileAtPositiveBarrierSlope
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Theorems.hex_1d.hex_5e.Thm_Noba2018_Periodic_lemma5_4
import Theorems.hex_d8.hex_1d.Thm_Noba2018_Periodic_mixtureScoreIntegrable
import Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Theorems.hex_49.hex_fa.Thm_Noba2018_Periodic_oneSignCompensatedScore
import Theorems.hex_64.hex_15.Thm_Noba2018_Periodic_oneSignSlopeCap
import Theorems.hex_8f.hex_8e.Thm_Noba2018_Periodic_lowerSlopeFromMixture
import Theorems.hex_8c.hex_92.Thm_Noba2018_Periodic_zeroBarrierProfileApprox
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    (∀ x, 0 < x → x < b → 1 ≤ deriv f x) ∧
    (∀ x > b, 0 ≤ deriv f x ∧ deriv f x ≤ 1) := by
  dsimp only
  let b := candidate L q r W
  let f := profile L q r W V b
  let θ := phi L (q+r)
  let C := θ*g L q r W b
  let A := (deriv L.ψ θ)⁻¹
  let G (t : ℝ) := mixtureG L q r W t b
  obtain ⟨hθ,hRθ,hDomθ⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  obtain ⟨hδ,μ,hμ,hInv,hI⟩ := cmScaleMixture L (q+r) (add_pos hq hr) V hV hcm hθ hRθ.1.2
    (fun s hs => (hDomθ s (hθ.trans hs).le).1 hs)
  letI : IsFiniteMeasure μ := hμ.1
  obtain ⟨_,_,hWreg,hVreg,hOriginEq,_,_,hCurv,_⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hWone : ContDiffOn ℝ 1 W (Ioi 0) := hWreg.of_le le_top
  have hVtwo : ContDiffOn ℝ 2 V (Ioi 0) := hVreg.of_le le_top
  have hWder (x : ℝ) (hx : 0 < x) : HasDerivAt W (deriv W x) x :=
    ((hWone.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hMono (F : ℝ → ℝ) (hn : ∀ y < 0, F y = 0) (hp : ∀ y ≥ 0, 0 ≤ F y)
      (hm : MonotoneOn F (Ici 0)) : Monotone F := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hm ha (ha.trans hab) hab
    · rw [hn a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hp b hb
      · rw [hn b (lt_of_not_ge hb)]
  have hWM := hMono W hW.1 hW.2.1 hW.2.2.2.1
  have hP1 (a : ℝ) (ha : 0 < a) : HasDerivAt (profile L q r W V a)
      (r*deriv W a/(θ*g L q r W a)) a :=
    profileAtPositiveBarrierSlope W V r (θ*g L q r W a) a ha
      hW.2.2.1 hV.2.2.1 hW.2.2.2.1 hV.2.2.2.1 hV.2.1 hV.1 (hWder a ha).differentiableAt
  have hKconv := Bridges.two_discount_scale_convolution L hL q r hq hr W V hW hV
  have hRepEq := (lemma5_4 L hL q r hq hr W V hW hV hcm μ hμ).2.2
  obtain ⟨hb,_,hPos,hZero⟩ := proposition4_1 L hL q r hq hr W V hW hV hcm
  have hDen (u : ℝ) (hu : 0 ≤ u) : 0 < θ*g L q r W u :=
    mul_pos hθ ((resolvent L hL q r hq hr W V hW hV).2.2.2.2 u hu)
  have hC : 0 < C := hDen b hb
  have hC0 : 0 < θ*g L q r W 0 := hDen 0 le_rfl
  have hFit : 0 < b → b < classicalBarrier W ∧ r*deriv W b = C := by
    intro hp
    have hh : hPositiveAtZero L q r W := by
      by_contra hn
      exact hp.ne' (hZero hn).1
    exact ⟨(hPos hh).2.1,(hPos hh).2.2.1⟩
  have hWtwo : ContDiffOn ℝ 2 W (Ioi 0) := hWreg.of_le le_top
  have hWd1 : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hWtwo).2.2
  have hWd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ (deriv W) x :=
    (hWd1.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)
  have hAnti : AntitoneOn (deriv W) (Ioo 0 (classicalBarrier W)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact hWd1.continuousOn.mono (fun _ hz => hz.1)
    · rw [interior_Ioo]
      exact fun x hx => (hWd x hx.1).differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      have hEq : iteratedDeriv 2 W = deriv (deriv W) := by
        simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := W))
      rw [← hEq]
      exact (hCurv x hx.1 hx.2).le
  have hDmon (u : ℝ) (hu : 0 < u) (hub : u ≤ b) : deriv W b ≤ deriv W u := by
    have hp := hu.trans_le hub
    exact hAnti ⟨hu,hub.trans_lt (hFit hp).1⟩ ⟨hp,(hFit hp).1⟩ hub
  have hBelow (y : ℝ) (hy0 : 0 < y) (hy : y ≤ b) : deriv f y = r*deriv W y/C := by
    rcases hy.lt_or_eq with hlt | rfl
    · have hD := ((hWder y hy0).const_mul r).div_const C
      apply (hD.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact (Bridges.periodic_profile_below_barrier_and_zero_barrier L q r W V hV.1
        hKconv b z).1 (show z < b from hz).le
    · exact (hP1 b hy0).deriv
  have hB : 0 < b → deriv f b = 1 := by
    intro hp
    rw [hBelow b hp le_rfl,(hFit hp).2,div_self hC.ne']
  have hSq : b = 0 ∨ C = r*deriv W b := by
    rcases hb.eq_or_lt with he | hp
    · exact Or.inl he.symm
    · exact Or.inr (hFit hp).2.symm
  have hDI : IntervalIntegrable (deriv W) volume 0 b := by
    have hc : ContinuousOn W (uIcc (0 : ℝ) b) := by
      rw [uIcc_of_le hb]; exact hW.2.2.1.mono Icc_subset_Ici_self
    have hmin : min (0:ℝ) b = 0 := min_eq_left hb
    have hD (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) :=
      hWder u (hmin ▸ hu.1)
    exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hc hD (fun _ _ => hWM.deriv_nonneg)
  obtain ⟨a,ha,haL,haR⟩ := oneSignCompensatedScore (deriv W) r (W 0) C b hr (hW.2.1 0 le_rfl)
    hC hb hSq hDI hDmon
  have hK0 : mixtureK L q r μ = r*(A/θ+∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) := by
    unfold mixtureK
    simp only [one_div]
    congr 2
    have hθn : θ ≠ 0 := hθ.ne'
    have hδn : deriv L.ψ θ ≠ 0 := hδ.ne'
    change (θ*deriv L.ψ θ)⁻¹ = (deriv L.ψ θ)⁻¹/θ
    field_simp [hθn,hδn]
  have hK1 : mixtureK L q r μ = r/(q+r) := by
    rw [hK0,hI]
    have hθn : θ ≠ 0 := hθ.ne'
    have hδn : deriv L.ψ θ ≠ 0 := hδ.ne'
    change r*((deriv L.ψ θ)⁻¹/θ+((q+r)⁻¹-(θ*deriv L.ψ θ)⁻¹)) = r/(q+r)
    field_simp [hθn,hδn,(add_pos hq hr).ne'] <;> ring
  have hG (t : ℝ) : G t = t+r*W 0+r*(∫ u in (0 : ℝ)..b,Real.exp (u*t)*deriv W u)-
      Real.exp (t*b)*C/t := by dsimp [G,mixtureG,C,θ]; ring
  have hGlo (t : ℝ) (ht : 0 < t) : -(Real.exp (t*b)*C/t) ≤ G t := by
    rw [hG]
    have hJ : 0 ≤ ∫ u in (0 : ℝ)..b,Real.exp (u*t)*deriv W u :=
      intervalIntegral.integral_nonneg_of_forall hb
        (fun u => mul_nonneg (Real.exp_pos _).le hWM.deriv_nonneg)
    linarith [mul_nonneg hr.le (hW.2.1 0 le_rfl),mul_nonneg hr.le hJ]
  have hApprox (x : ℝ) (hx : b < x) (ε : ℝ) (hε : 0 < ε) :
      ∃ y, 0 < y ∧ b ≤ y ∧ y ≤ x ∧ deriv f y ≤ 1+ε := by
    by_cases hp : 0 < b
    · exact ⟨b,hp,le_rfl,hx.le,by rw [hB hp]; linarith⟩
    have hb0 : b = 0 := le_antisymm (le_of_not_gt hp) hb
    let C₀ := θ*g L q r W 0
    have hz : Ztilt L q r W 0 = 1 := by simp [Ztilt,AvramDividend.Penalty2015.exponentialScale]
    have hC₀ : C₀/r = θ^2/r-θ*W 0 := by
      dsimp [C₀]
      rw [g,hz,mul_one]
      field_simp [hr.ne'] <;> ring
    have hO : rightSlopeZero W ≤ ((C₀/r : ℝ) : EReal) := by
      rw [hC₀,← hOriginEq]
      exact le_of_not_gt (fun h => hp (hPos h).1)
    let F (z : ℝ) := r*(W z+r*Noba2018.Periodic.convolution W V 0 z-r*W 0*Wbar V z)/C₀-r*Wdouble V z
    obtain ⟨hF,hF2⟩ := profileZeroBarrierC2 W V r C₀ hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hVtwo hKconv
    have hFd (y : ℝ) (hy : 0 < y) : DifferentiableAt ℝ F y :=
      (((hF2.of_le (by norm_num)).differentiableOn_one y hy).differentiableAt (Ioi_mem_nhds hy))
    obtain ⟨y,hy0,hyx,hyD⟩ := zeroBarrierProfileApprox W V r C₀ x hr hC0 (hb.trans_lt hx)
      hW.2.2.1 hV.2.2.1 hW.2.2.2.1 hV.2.2.2.1 hV.2.1 hO hF hFd ε hε
    have hEq : f = F := by
      change profile L q r W V b = F
      rw [hb0]
      funext z
      simp only [profile,sub_zero,F,C₀,θ]
    exact ⟨y,hy0,by simpa only [hb0] using hy0.le,hyx,by rw [hEq]; exact hyD⟩
  have hRep (y : ℝ) (hy : 0 < y) (hby : b ≤ y) :
      IntegrableOn (fun t => Real.exp (-t*y)*G t) (Ioi 0) μ ∧
      deriv f y = mixtureK L q r μ+r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*y)*G t ∂μ)/C := by
    refine ⟨?_,hRepEq b hb y hy hby⟩
    simp_rw [hG]
    exact mixtureScoreIntegrable μ (deriv W) r (W 0) C b y hb hy hby (measurable_deriv W) hDI hInv
  change (∀ x, 0 < x → x < b → 1 ≤ deriv f x) ∧
    (∀ x > b, 0 ≤ deriv f x ∧ deriv f x ≤ 1)
  constructor
  · intro x hx hxb
    rw [hBelow x hx hxb.le]
    apply (le_div_iff₀ hC).2
    simpa only [one_mul,← (hFit (hx.trans hxb)).2] using mul_le_mul_of_nonneg_left (hDmon x hx hxb.le) hr.le
  · intro x hbx
    have hx := hb.trans_lt hbx
    obtain ⟨hIx,hxRep⟩ := hRep x hx hbx.le
    have hL := lowerSlopeFromMixture μ G r C A θ b x hr hC (inv_pos.mpr hδ) hθ hbx.le hGlo
      (by simpa only [one_div] using hInv) hIx
    have hLow : 0 ≤ deriv f x := by
      simp only [one_div] at hL
      rw [← hK0] at hL
      exact (div_nonneg (mul_nonneg hr.le (inv_nonneg.mpr hδ.le)) hθ.le).trans (hL.trans_eq hxRep.symm)
    refine ⟨hLow,?_⟩
    have hKle : mixtureK L q r μ ≤ 1 := by rw [hK1]; exact (div_le_one₀ (add_pos hq hr)).2 (by linarith)
    exact oneSignSlopeCap μ G (deriv f) r C (mixtureK L q r μ) a b x hr.le hC hKle ha.le hx hbx.le
      (fun t ht hta => by rw [hG]; exact haL t ht hta)
      (fun t _ hat => by rw [hG]; exact haR t hat)
      hRep (hApprox x hbx)

#print axioms solution
