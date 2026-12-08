-- Prove2me | solution 1 for Noba2018.Periodic.candidatePositiveOfOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:09.881722+00:00
-- url     : https://prove2.me/submissions/754bab6b-1830-4992-bb73-b9d6ce88fee4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_7e.hex_16.Thm_Noba2018_Periodic_curvatureFromLaplaceMixture
import Theorems.hex_87.hex_88.Thm_Noba2018_Periodic_smoothFitFromMixture
import Theorems.hex_f6.hex_32.Thm_Noba2018_Periodic_originThresholdFromShape
import Theorems.hex_33.hex_0c.Thm_Noba2018_Periodic_candidateFromSmoothFitShape

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The selected barrier's positivity only needs the original q-scale.
It does not require the existence or selection of a second scale family. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hp : hPositiveAtZero L q r W) : 0 < candidate L q r W := by
  let α := phi L q
  let θ := phi L (q+r)
  let A := (deriv L.ψ α)⁻¹
  obtain ⟨hα,hRα,hDomα⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
  obtain ⟨hθ,hRθ,_⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  have hαθ : α < θ := (hDomα θ hθ.le).2 (by rw [hRθ.1.2]; linarith)
  obtain ⟨hδ,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hRα.1.2
    (fun s hs => (hDomα s (hα.trans hs).le).1 hs)
  letI : IsFiniteMeasure μ := hμ.1
  have hm (x : ℝ) (hx : 0 < x) : W x = A*Real.exp (α*x)-
      ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    dsimp [A,α]
    ring
  obtain ⟨_,_,h2l,h2r⟩ := curvatureFromLaplaceMixture μ A α W (inv_pos.mpr hδ) hα hm
  obtain ⟨hH,htail⟩ := smoothFitFromMixture L q r hr W hW hθ hαθ hRθ.1.2 μ hμ
  let c := classicalBarrier W
  let F := h L q r W
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hT := originThresholdFromShape L q r hr W hW.2.2.1 hRθ.1.2
    (fun b hb => (hH b hb).1) h2l h2r htail
  have hC := candidateFromSmoothFitShape F c hc
    (fun x hx => (hH x hx).1.continuousAt.continuousWithinAt)
    (fun x hx hxc => by
      rw [(hH x hx).1.deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) (h2l x hx hxc))
    (fun x hcx => by
      rw [(hH x (hc.trans_lt hcx)).1.deriv]
      exact mul_pos (mul_pos hr (Real.exp_pos _)) (h2r x hcx)) htail
  exact (hC.2.2.1 (hT.1 hp)).1

#print axioms solution
