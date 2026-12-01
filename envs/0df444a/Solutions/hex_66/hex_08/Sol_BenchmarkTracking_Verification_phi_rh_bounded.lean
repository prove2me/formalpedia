-- Prove2me | solution 1 for BenchmarkTracking.Verification.phi_rh_bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:06:57.514596+00:00
-- url     : https://prove2.me/submissions/f6ecbd02-a2b2-4298-b591-866c1813cbe3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Theorems.hex_da.hex_1a.Thm_BenchmarkTracking_Verification_lemma_3_4
import Theorems.hex_df.hex_b2.Thm_BenchmarkTracking_Verification_phi_mixed_difference

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.Mixed

theorem nebot_aux {x : ℝ} (hx : 0 ≤ x) : (𝓝[Ici (0:ℝ) \ {x}] x).NeBot := by
  have : 𝓝[Ioi x] x ≤ 𝓝[Ici (0:ℝ) \ {x}] x :=
    nhdsWithin_mono _ (fun y hy => ⟨le_trans hx (le_of_lt hy), ne_of_gt hy⟩)
  exact Filter.NeBot.mono inferInstance this

theorem deriv_bound {f : ℝ → ℝ} {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L)
    (h : ∀ y, 0 ≤ y → y ≠ x → |slope f x y| ≤ L) : |derivWithin f (Ici 0) x| ≤ L := by
  by_cases hd : DifferentiableWithinAt ℝ f (Ici 0) x
  · have := nebot_aux hx
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
    apply le_of_tendsto ht.abs
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h y hy.1 hy.2
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, abs_zero]; exact hL

theorem deriv_diff_bound {f₁ f₂ : ℝ → ℝ} {x K : ℝ} (hx : 0 ≤ x)
    (h1 : DifferentiableWithinAt ℝ f₁ (Ici 0) x) (h2 : DifferentiableWithinAt ℝ f₂ (Ici 0) x)
    (h : ∀ y, 0 ≤ y → y ≠ x → |slope f₁ x y - slope f₂ x y| ≤ K) :
    |derivWithin f₁ (Ici 0) x - derivWithin f₂ (Ici 0) x| ≤ K := by
  have := nebot_aux hx
  have t1 := hasDerivWithinAt_iff_tendsto_slope.mp h1.hasDerivWithinAt
  have t2 := hasDerivWithinAt_iff_tendsto_slope.mp h2.hasDerivWithinAt
  apply le_of_tendsto (t1.sub t2).abs
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y hy.1 hy.2

/-- A `C²` function on the closed quadrant whose mixed (rectangle) differences are bounded by
`L |Δr| |Δh|` has its mixed partial `∂_h ∂_r φ` bounded by `L`. -/
theorem mixed_bound {φ : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hC : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => φ q.1 q.2) (Ici 0 ×ˢ Ici 0))
    (hM : ∀ r₁ r₂ h₁ h₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ h₁ → 0 ≤ h₂ →
      |φ r₁ h₁ - φ r₂ h₁ - φ r₁ h₂ + φ r₂ h₂| ≤ L * |r₁ - r₂| * |h₁ - h₂|)
    (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    |pd2₂ (pd2₁ φ (Ici 0)) (Ici 0) r h| ≤ L := by
  have hdiff : ∀ h' : ℝ, 0 ≤ h' → DifferentiableWithinAt ℝ (fun a => φ a h') (Ici 0) r := by
    intro h' hh'
    have : ContDiffOn ℝ 2 (fun a : ℝ => φ a h') (Ici 0) :=
      hC.comp (contDiffOn_id.prodMk contDiffOn_const) (fun a ha => ⟨ha, hh'⟩)
    exact this.differentiableOn (by norm_num) r hr
  unfold pd2₂
  apply deriv_bound hh hL
  intro y hy hyh
  rw [slope_def_field]
  unfold pd2₁
  have key : |derivWithin (fun a => φ a y) (Ici 0) r - derivWithin (fun a => φ a h) (Ici 0) r|
      ≤ L * |y - h| := by
    apply deriv_diff_bound hr (hdiff y hy) (hdiff h hh)
    intro x hx hxr
    rw [slope_def_field, slope_def_field, ← sub_div, abs_div,
      div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxr))]
    have := hM x r y h hx hr hy hh
    calc |φ x y - φ r y - (φ x h - φ r h)| = |φ x y - φ r y - φ x h + φ r h| := by ring_nf
      _ ≤ L * |x - r| * |y - h| := this
      _ = L * |y - h| * |x - r| := by ring
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hyh))]
  exact key

end BenchmarkTracking.Verification.Mixed

open BenchmarkTracking.Verification BenchmarkTracking.Verification.Mixed

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → |phiRH M ρ Pr B r h| ≤ M.beta := by
  intro r h hr hh
  have hβ : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  exact mixed_bound hβ.le (lemma_3_4 M hM ρ hρ0 hσB Pr B hB).2
    (phi_mixed_difference M hM ρ hρ0 hσB Pr B hB) r h hr hh
