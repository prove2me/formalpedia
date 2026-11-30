-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:49.797539+00:00
-- url     : https://prove2.me/submissions/247be21f-ad16-495e-9acb-a23f4dcffaf9

import Mathlib
import Definitions.hex_42.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuWeightChartSmooth
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Theorems.hex_93.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_eval_5700223eb035
import Theorems.hex_f2.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_mul_6188985f426a
import Theorems.hex_ef.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_mul_acfc3014ac29
import Theorems.hex_53.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_valAt_eq_ef931fa7190d
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuWeightChartSmooth
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
omit [Algebra ℚ Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.MuWeightChartSmooth
theorem _root_.solution {y : (Σ k, ι k) → Ω} {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ}
    {t : Fin m → ℂ} (hγ : ∀ p, ContDiffAt ℝ 2 (fun t' => γ t' p) t)
    (hP : ∀ᶠ t' in 𝓝 t, γ t' ∈ mcPts (mCoordIdeal y)) {a : Ω} {v : ℂ}
    (hv : IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y a (γ t) v) :
    ContDiffAt ℝ 2 (fun t' => valAt y a (γ t')) t ∧ valAt y a (γ t) = v ∧
      ∀ᶠ t' in 𝓝 t, IsValueAt y a (γ t') (valAt y a (γ t')) := by
  obtain ⟨d, g, h, hg, hh, hy, hyg, hz, hgv⟩ := hv
  have hG := contDiffAt_eval hγ (map (Int.castRingHom ℂ) g)
  have hH := contDiffAt_eval hγ (map (Int.castRingHom ℂ) h)
  have hval : ∀ᶠ t' in 𝓝 t, IsValueAt y a (γ t') (eval (γ t') (map (Int.castRingHom ℂ) g) /
      eval (γ t') (map (Int.castRingHom ℂ) h)) ∧ γ t' ∈ mcPts (mCoordIdeal y) := by
    filter_upwards [hP, hH.continuousAt.eventually_ne hz] with t' h1 h2
    exact ⟨⟨d, g, h, hg, hh, hy, hyg, h2, rfl⟩, h1⟩
  have hev : ∀ᶠ t' in 𝓝 t, valAt y a (γ t') =
      eval (γ t') (map (Int.castRingHom ℂ) g) * (eval (γ t') (map (Int.castRingHom ℂ) h))⁻¹ := by
    filter_upwards [hval] with t' h1
    rw [valAt_eq h1.2 h1.1, div_eq_mul_inv]
  refine ⟨(hG.mul (hH.fun_inv hz)).congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [hev.self_of_nhds, hgv, mul_inv_cancel_right₀ hz]
  · filter_upwards [hval] with t' h1
    rw [valAt_eq h1.2 h1.1]
    exact h1.1
end GroundTheory.Heights₂.Heights.LowerBoundFree.MuWeightChartSmooth
