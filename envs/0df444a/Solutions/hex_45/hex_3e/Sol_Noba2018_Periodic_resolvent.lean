-- Prove2me | solution 1 for Noba2018.Periodic.resolvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:35:53.037824+00:00
-- url     : https://prove2.me/submissions/20625ef9-77af-4a64-8762-dbc6678562e1

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_c0.hex_0b.Thm_Noba2018_Periodic_Bridges_two_discount_scale_convolution
import Theorems.hex_59.hex_40.Thm_Noba2018_Periodic_Bridges_tiltedScaleTail
import Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
import Theorems.hex_ff.hex_00.Thm_Noba2018_Periodic_Bridges_tiltedStrictMean
import Theorems.hex_09.hex_74.Thm_Noba2018_Periodic_Bridges_scaleUnboundedFromPole
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    (∀ x : ℝ, V x-W x = r*convolution W V 0 x) ∧
    (∀ x : ℝ, Ztilt L q r W x =
      r*(∫ y in Ioi (0 : ℝ), Real.exp (-phi L (q+r)*y)*W (x+y))) ∧
    (∀ x : ℝ, 0 < Ztilt L q r W x) ∧
    (∀ x > 0, HasDerivAt (Ztilt L q r W) (g L q r W x) x) ∧
    (∀ b ≥ 0, 0 < g L q r W b) := by
  classical
  have hc := Noba2018.Periodic.Bridges.two_discount_scale_convolution L hL q r hq hr W V hW hV
  let θ := phi L (q+r)
  obtain ⟨hθ,hθRoot,_⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
    L hL (q+r) (add_pos hq hr)
  obtain ⟨hφ,hφRoot,hDomain⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
    L hL q hq
  have hψθ : L.ψ θ = q+r := hθRoot.1.2
  have hLap := hW.2.2.2.2 θ hθ.le (by rw [hψθ]; linarith)
  change IntegrableOn (fun y : ℝ => Real.exp (-(θ*y))*W y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), Real.exp (-(θ*y))*W y) = (L.ψ θ-q)⁻¹ at hLap
  simp only [← neg_mul,hψθ,add_sub_cancel_left] at hLap
  have hForm (x : ℝ) : Ztilt L q r W x =
      if x < 0 then Real.exp (θ*x) else
        Real.exp (θ*x)-r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y) := by
    unfold Ztilt AvramDividend.Penalty2015.exponentialScale
    change (if x < 0 then Real.exp (θ*x) else Real.exp (θ*x)+(q-L.ψ θ)*
      (∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y)) = _
    rw [hψθ,show q - (q+r) = -r by ring]
    simp only [neg_mul,sub_eq_add_neg]
  have hTail (x : ℝ) : Ztilt L q r W x =
      r*∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (x+y) :=
    (hForm x).trans (Noba2018.Periodic.Bridges.tiltedScaleTail W r θ hr
      hW.1 hLap.1 hLap.2 x)
  have hMono : Monotone W := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [hW.1 x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact hW.2.1 y hy
      · rw [hW.1 y (lt_of_not_ge hy)]
  have hDer (x : ℝ) (hx : 0 < x) : HasDerivAt (Ztilt L q r W) (g L q r W x) x := by
    simpa only [← hForm,g] using Noba2018.Periodic.Bridges.tiltedScaleDerivative
      W r θ x hx hW.2.2.1 hMono.measurable
  have hUnbd (b : ℝ) (hb : 0 ≤ b) : ∃ c ≥ b, W b < W c := by
    let φ := phi L q
    have H (s : ℝ) (hs : φ < s) : q < L.ψ s := (hDomain s (hφ.trans hs).le).1 hs
    have hcont : Tendsto L.ψ (𝓝[>] φ) (𝓝 q) := by
      have ht := ((levy_laplace_exponent_continuousOn_nonnegative L)
        φ hφ.le).mono (show Ioi φ ⊆ Ici 0 from fun z hz => hφ.le.trans (le_of_lt hz))
      exact hφRoot.1.2 ▸ ht
    obtain ⟨c,_,hw⟩ := Noba2018.Periodic.Bridges.scaleUnboundedFromPole
      L.ψ W q φ (W b) hφ (hW.2.1 b hb) hcont H
      (fun s hs => by simpa only [neg_mul] using hW.2.2.2.2 s (hφ.trans hs).le (H s hs))
    exact ⟨c, le_of_not_gt (fun hc' => (not_lt_of_ge (hMono hc'.le)) hw),hw⟩
  have hShift (b : ℝ) (hb : 0 ≤ b) :
      IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (b+y)) (Ioi 0) := by
    let f (z : ℝ) := Real.exp (-θ*z)*W z
    let m (y : ℝ) := y+b
    have hEmb : MeasurableEmbedding m :=
      (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
    have hPres : MeasurePreserving m volume volume := measurePreserving_add_right volume b
    have hEq : m ⁻¹' Ioi b = Ioi 0 := by ext y; simp [m]
    have hI : IntegrableOn (f∘m) (Ioi 0) := by
      rw [← hEq]
      exact (hPres.integrableOn_comp_preimage hEmb).2 (hLap.1.mono_set (Ioi_subset_Ioi hb))
    have hI' : IntegrableOn (fun y => Real.exp (θ*b)*(f∘m) y) (Ioi 0) :=
      hI.const_mul (Real.exp (θ*b))
    refine hI'.congr_fun ?_ measurableSet_Ioi
    intro y _
    change Real.exp (θ*b)*(Real.exp (-θ*(y+b))*W (y+b)) = Real.exp (-θ*y)*W (b+y)
    rw [← mul_assoc,← Real.exp_add,show θ*b + -θ*(y+b) = -θ*y by ring,add_comm y b]
  have hG (b : ℝ) (hb : 0 ≤ b) : 0 < g L q r W b := by
    have hh := Noba2018.Periodic.Bridges.tiltedStrictMean
      W θ b hθ hb hW.2.2.2.1 (hUnbd b hb) (hShift b hb)
    unfold g
    rw [hTail b]
    nlinarith [mul_lt_mul_of_pos_left hh hr]
  refine ⟨hc,hTail,?_,hDer,hG⟩
  intro x
  by_cases hx : x < 0
  · rw [hForm,if_pos hx]
    exact Real.exp_pos _
  · have hh := hG x (le_of_not_gt hx)
    have hWx := hW.2.1 x (le_of_not_gt hx)
    unfold g at hh
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hθ.le h, mul_nonneg hr.le hWx]
