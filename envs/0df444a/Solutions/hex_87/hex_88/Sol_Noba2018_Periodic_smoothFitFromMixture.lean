-- Prove2me | solution 1 for Noba2018.Periodic.smoothFitFromMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:04.472484+00:00
-- url     : https://prove2.me/submissions/9cade8e0-e607-4877-8d02-e023ea8b14af

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_22.hex_e8.Thm_Noba2018_Periodic_laplaceMixtureWeightedTails
import Theorems.hex_8a.hex_35.Thm_Noba2018_Periodic_laplaceMixtureWeightedDecay
import Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
import Theorems.hex_3e.hex_27.Thm_Noba2018_Periodic_smoothFitFunctionTendsZero
import Theorems.hex_69.hex_92.Thm_Noba2018_Periodic_smoothFitCalculus

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

/-- The actual smooth-fit score and its improper tail identity from one genuine
finite scale mixture; no q+r scale or circular analytic-domain hypothesis. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hθ : 0 < phi L (q+r)) (hαθ : phi L q < phi L (q+r))
    (hroot : L.ψ (phi L (q+r)) = q+r) (μ : Measure ℝ) (hμ : ScaleMixture L q W μ) :
    (∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
    Tendsto (h L q r W) atTop (𝓝 0) := by
  let θ := phi L (q+r)
  let α := phi L q
  let A := (deriv L.ψ α)⁻¹
  letI : IsFiniteMeasure μ := hμ.1
  have hμ' (x : ℝ) (hx : 0 < x) :
      W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    dsimp [A,α]
    ring
  have hDec := laplaceMixtureWeightedDecay μ A α θ W hαθ hθ hμ'
  have h0 := hDec 0
  have h1 := hDec 1
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  have hlim := smoothFitFunctionTendsZero L q r hr W hW hθ.le hroot h0 h1
  have hd := (laplaceMixtureCurve μ A α W hμ').2
  have hIn := laplaceMixtureWeightedTails μ A α θ W hαθ hθ hμ'
  have hWm : Measurable W := by
    have hc : Continuous (fun x : ℝ => W (max x 0)) := hW.2.2.1.comp_continuous
      (continuous_id.max continuous_const) (fun x => (le_max_right x 0 : 0 ≤ max x 0))
    have he : W = (Iio (0:ℝ)).piecewise (fun _ => 0) (fun x => W (max x 0)) := by
      funext x
      by_cases hx : x < 0
      · rw [hW.1 x hx,piecewise_eq_of_mem _ _ _ (show x ∈ Iio (0:ℝ) from hx)]
      · have hx' : x ∉ Iio (0:ℝ) := hx
        rw [piecewise_eq_of_notMem _ _ _ hx', max_eq_left (le_of_not_gt hx)]
    rw [he]
    exact measurable_const.piecewise measurableSet_Iio hc.measurable
  have hZ (x : ℝ) (hx : 0 < x) : HasDerivAt (Ztilt L q r W) (g L q r W x) x := by
    have he : Ztilt L q r W = fun x : ℝ => if x < 0 then Real.exp (θ*x) else
        Real.exp (θ*x)-r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y) := by
      funext u
      unfold Ztilt AvramDividend.Penalty2015.exponentialScale
      rw [hroot]
      split
      · rfl
      · change Real.exp (θ*u)+(q-(q+r))*(∫ y in (0:ℝ)..u, Real.exp (θ*(u-y))*W y) = _
        ring
    have hh := Bridges.tiltedScaleDerivative W r θ x hx hW.2.2.1 hWm
    dsimp only at hh
    unfold g
    simpa only [he] using hh
  exact ⟨smoothFitCalculus L q r W
    (fun x hx => by simpa only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] using hd 0 x hx)
    (fun x hx => by simpa only [iteratedDeriv_one] using hd 1 x hx) hZ (hIn 2) hlim,hlim⟩

