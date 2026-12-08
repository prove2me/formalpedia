-- Prove2me | solution 1 for Noba2018.Periodic.proposition4_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:13:58.692519+00:00
-- url     : https://prove2.me/submissions/d098ea32-e236-4a7a-8d21-7cb622d4e83d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_cb.hex_b9.Thm_Noba2018_Periodic_h_identity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Theorems.hex_43.hex_ac.Thm_Noba2018_Periodic_positiveSmoothFitShapeFromOriginLiminf
import Theorems.hex_33.hex_0c.Thm_Noba2018_Periodic_candidateFromSmoothFitShape

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

private theorem originThresholdFromShape {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ) (hW : ContinuousOn W (Ici 0))
    (hroot : L.ψ (phi L (q+r)) = q+r)
    (hD : ∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b)
    (h2left : ∀ y, 0 < y → y < classicalBarrier W → iteratedDeriv 2 W y < 0)
    (h2right : ∀ y > classicalBarrier W, 0 < iteratedDeriv 2 W y)
    (hlim : Tendsto (h L q r W) atTop (𝓝 0)) :
    hPositiveAtZero L q r W ↔ ∃ b > 0, 0 < h L q r W b := by
  let θ := phi L (q+r)
  let c := classicalBarrier W
  let F := h L q r W
  let Wext (y : ℝ) := W (max y 0)
  have hwc : Continuous Wext := hW.comp_continuous (continuous_id.max continuous_const)
    (fun y => (le_max_right y 0 : 0 ≤ max y 0))
  let I (u : ℝ) := ∫ y in (0 : ℝ)..u, Real.exp (θ*(u-y))*Wext y
  have hI : Continuous I := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
    have he : Continuous (fun p : ℝ × ℝ => Real.exp (θ*(p.1-p.2))) := by fun_prop
    exact he.mul (hwc.comp continuous_snd)
  have hZc : Tendsto (Ztilt L q r W) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hI0 : I 0 = 0 := by simp [I]
    have hT : Continuous (fun b : ℝ => Real.exp (θ*b)-r*I b) :=
      (by fun_prop : Continuous (fun b : ℝ => Real.exp (θ*b))).sub (hI.const_mul r)
    have hT0 := hT.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [hI0, mul_zero, Real.exp_zero, sub_zero] at hT0
    refine hT0.congr' ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioi 0)] with b hb
    have hb' : 0 < b := hb
    have hII : I b = ∫ y in (0 : ℝ)..b, Real.exp (θ*(b-y))*W y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hb'.le] at hy
      simp [Wext, max_eq_left hy.1]
    rw [hII]
    unfold Ztilt AvramDividend.Penalty2015.exponentialScale
    rw [if_neg hb'.not_gt,hroot]
    change Real.exp (θ*b)-r*(∫ y in (0:ℝ)..b, Real.exp (θ*(b-y))*W y) = _
    ring
  have hTw : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
    (hW.continuousWithinAt self_mem_Ici).mono Ioi_subset_Ici_self
  let K (b : ℝ) := θ*g L q r W b/r
  let ρ (b : ℝ) := Real.exp (θ*b)/r
  have hK : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 (θ^2/r-θ*W 0)) := by
    have hk := ((hZc.const_mul θ).sub (hTw.const_mul r)).const_mul θ |>.div_const r
    have he : θ*(θ*1-r*W 0)/r = θ^2/r-θ*W 0 := by field_simp [hr.ne'] <;> ring
    rw [he] at hk
    exact hk
  have hρ : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 (1/r)) := by
    have hc : Continuous (fun b : ℝ => Real.exp (θ*b)/r) := by fun_prop
    simpa only [mul_zero,Real.exp_zero] using
      hc.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hρpos (b : ℝ) (_hb : 0 < b) : 0 < ρ b := div_pos (Real.exp_pos _) hr
  have he (b : ℝ) (_hb : 0 < b) : deriv W b = K b + ρ b*F b := by
    have hexp : Real.exp (θ*b)*Real.exp (-θ*b) = 1 := by
      rw [← Real.exp_add, show θ*b + -θ*b = 0 by ring, Real.exp_zero]
    change deriv W b = θ*g L q r W b/r + Real.exp (θ*b)/r*
      (Real.exp (-θ*b)*(r*deriv W b-θ*g L q r W b))
    have he' : Real.exp (θ*b)/r*(Real.exp (-θ*b)*(r*deriv W b-θ*g L q r W b)) =
        (r*deriv W b-θ*g L q r W b)/r := by
      calc
        _ = (Real.exp (θ*b)*Real.exp (-θ*b))*(r*deriv W b-θ*g L q r W b)/r := by ring
        _ = _ := by rw [hexp,one_mul]
    rw [he']
    field_simp [hr.ne'] <;> ring
  have hanti : StrictAntiOn F (Ioc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
    · intro b hb
      exact (hD b hb.1).continuousAt.continuousWithinAt
    · intro b hb
      rw [interior_Ioc] at hb
      rw [(hD b hb.1).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) (h2left b hb.1 hb.2)
  have hnonpos (b : ℝ) (hb : 0 < b) (hbc : c ≤ b) : F b ≤ 0 := by
    have hmono : StrictMonoOn F (Ici b) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici b)
      · intro y hy
        exact (hD y (hb.trans_le hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hD y (hb.trans hy)).deriv]
        exact mul_pos (mul_pos hr (Real.exp_pos _)) (h2right y (hbc.trans_lt hy))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop b] with y hy
    exact hmono.monotoneOn self_mem_Ici (mem_Ici.mpr hy) hy
  exact positiveSmoothFitShapeFromOriginLiminf (deriv W) K ρ F _ _ (one_div_pos.mpr hr)
    hK hρ hρpos he (fun x hx hp y hy => by
      have hxc : x ≤ c := le_of_not_gt (fun h => (not_lt_of_ge (hnonpos x hx h.le)) hp)
      exact hanti.antitoneOn ⟨hy.1,hy.2.le.trans hxc⟩ ⟨hx,hxc⟩ hy.2.le)

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    0 ≤ b ∧ b ≤ classicalBarrier W ∧
    (hPositiveAtZero L q r W →
      0 < b ∧ b < classicalBarrier W ∧ smoothFit L q r W b ∧
      ∀ y > 0, (0 ≤ h L q r W y ↔ y ≤ b)) ∧
    (¬ hPositiveAtZero L q r W →
      b = 0 ∧ ∀ y > 0, h L q r W y ≤ 0) := by
  obtain ⟨_,_,_,_,_,_,_,h2l,h2r⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  obtain ⟨hH,htail⟩ := h_identity L hL q r hq hr W V hW hV hcm
  obtain ⟨_,hRoot,_⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  let c := classicalBarrier W
  let F := h L q r W
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hT := originThresholdFromShape L q r hr W hW.2.2.1 hRoot.1.2
    (fun b hb => (hH b hb).1) h2l h2r htail
  have hC := candidateFromSmoothFitShape F c hc
    (fun x hx => (hH x hx).1.continuousAt.continuousWithinAt)
    (fun x hx hxc => by
      rw [(hH x hx).1.deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) (h2l x hx hxc))
    (fun x hcx => by
      rw [(hH x (hc.trans_lt hcx)).1.deriv]
      exact mul_pos (mul_pos hr (Real.exp_pos _)) (h2r x hcx)) htail
  refine ⟨hC.1,hC.2.1,?_,?_⟩
  · intro hp
    obtain ⟨hb,hbc,hz,hs⟩ := hC.2.2.1 (hT.1 hp)
    refine ⟨hb,hbc,?_,hs⟩
    unfold smoothFit
    change h L q r W (candidate L q r W) = 0 at hz
    unfold h at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _))
  · intro hp
    exact hC.2.2.2 (fun h => hp (hT.2 h))
