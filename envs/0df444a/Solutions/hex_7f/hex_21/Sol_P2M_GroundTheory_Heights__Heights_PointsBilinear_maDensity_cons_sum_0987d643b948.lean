-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PointsBilinear_maDensity_cons_sum_0987d643b948
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:12.871351+00:00
-- url     : https://prove2.me/submissions/661d4526-b77e-4101-9d3d-b3d7f6ea13e8

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_19.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsBilinear
import Definitions.hex_7d.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsIntegrable
import Definitions.hex_3e.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsBilinear
import Theorems.hex_cb.hex_08.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_contDiffAt_comp_c9cf4ea5c38f
import Theorems.hex_13.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_sum_d84903d63063
import Theorems.hex_31.hex_29.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_mixedDisc_update_sum_ae519e6d25de
import Theorems.hex_0c.hex_73.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_cons_dc6d4d8f0ae5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open scoped ContDiff
open GroundTheory.Heights₂.Heights.PointsBilinear
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PointsBilinear
theorem _root_.solution {n : ℕ} (L : Fin n → HermLine ι) {T : Type} [Fintype T]
    {u : T → ((Σ k, ι k) → ℂ) → ℝ} (hu : ∀ t, IsDegZeroSmooth (u t))
    {γ : (Fin (n + 1) → ℂ) → (Σ k, ι k) → ℂ} {y : Fin (n + 1) → ℂ}
    (hγ : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ γ y' ∧ ∀ k, ∃ i, γ y' ⟨k, i⟩ ≠ 0) :
    maDensity (fun j y' => (Fin.cons (fun z => ∑ t, u t z) (pot L) :
        Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) j (γ y')) y =
      ∑ t, maDensity (fun j y' => (Fin.cons (u t) (pot L) :
        Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) j (γ y')) y := by
  have hev := hγ.eventually_nhds
  have hc : ∀ t, ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => u t (γ y'')) y' := fun t => by
    filter_upwards [hev] with y' hy'
    exact contDiffAt_comp (hu t) (hy'.mono fun _ h => h.1) hy'.self_of_nhds.2
  have hH := cxHessian_sum (fun t y' => u t (γ y')) hc
  simp only [maDensity]
  rw [cxHessian_cons L _ (fun _ => 0) γ y]
  simp only [hH, mixedDisc_update_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cxHessian_cons L (u t) (fun _ => 0) γ y]
end GroundTheory.Heights₂.Heights.PointsBilinear
