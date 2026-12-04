-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_gradNorm_of_tendsto_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:26:32.622555+00:00
-- url     : https://prove2.me/submissions/eb94c27b-f411-4802-ade3-1c4c3ba45633

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem bps_gl_comp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V n → F) (hg : ContDiffOn ℝ ∞ g {y : V n | y ≠ 0})
    (f : ℕ → ℂ → V n) (w : ℂ → V n) (z : ℂ)
    (hf : ∀ᶠ k in atTop, DifferentiableAt ℝ (f k) z)
    (hw : DifferentiableAt ℝ w z) (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => fderiv ℝ (fun y => g (f k y)) z) atTop
      (𝓝 (fderiv ℝ (fun y => g (w y)) z)) := by
  have hO : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hPc : ContinuousOn (fderiv ℝ g) {y : V n | y ≠ 0} :=
    hg.continuousOn_fderiv_of_isOpen hO (by simp)
  have hPd : ∀ y : V n, y ≠ 0 → DifferentiableAt ℝ g y := fun y hy =>
    (hg.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hne : ∀ᶠ k in atTop, f k z ≠ 0 := hlim.eventually (isOpen_ne.mem_nhds hw₀)
  have hD : ∀ᶠ k in atTop, fderiv ℝ (fun y => g (f k y)) z =
      (fderiv ℝ g (f k z)).comp (fderiv ℝ (f k) z) := by
    filter_upwards [hne, hf] with k hk hk'
    exact fderiv_comp z (hPd _ hk) hk'
  have hDw : fderiv ℝ (fun y => g (w y)) z = (fderiv ℝ g (w z)).comp (fderiv ℝ w z) :=
    fderiv_comp z (hPd _ hw₀) hw
  have hP : Tendsto (fun k => fderiv ℝ g (f k z)) atTop (𝓝 (fderiv ℝ g (w z))) :=
    ((hPc (w z) hw₀).continuousAt (hO.mem_nhds hw₀)).tendsto.comp hlim
  rw [hDw]
  refine Tendsto.congr' (hD.mono fun k hk => hk.symm) ?_
  exact (isBoundedBilinearMap_comp.continuous.tendsto _).comp (hP.prodMk_nhds hdlim)

theorem bps_gl {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (f : ℕ → ℂ → V n) (w : ℂ → V n) (z : ℂ)
    (hf : ∀ᶠ k in atTop, DifferentiableAt ℝ (f k) z)
    (hw : DifferentiableAt ℝ w z) (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => gradNorm H (f k) z) atTop (𝓝 (gradNorm H w z)) := by
  have ha : ContDiffOn ℝ ∞ (aCoord H) {y : V n | y ≠ 0} := fun y hy =>
    (contDiffAt_aCoord_proj H hH y hy).1.contDiffWithinAt
  have hp : ContDiffOn ℝ ∞ (proj H) {y : V n | y ≠ 0} := fun y hy =>
    (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt
  unfold gradNorm
  exact ((bps_gl_comp _ ha f w z hf hw hw₀ hlim hdlim).norm).add
    ((bps_gl_comp _ hp f w z hf hw hw₀ hlim hdlim).norm)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (f : ℕ → ℂ → V n) (w : ℂ → V n) (z : ℂ)
    (hf : ∀ᶠ k in atTop, DifferentiableAt ℝ (f k) z)
    (hw : DifferentiableAt ℝ w z) (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => gradNorm H (f k) z) atTop (𝓝 (gradNorm H w z)) :=
  bps_gl H hH f w z hf hw hw₀ hlim hdlim
