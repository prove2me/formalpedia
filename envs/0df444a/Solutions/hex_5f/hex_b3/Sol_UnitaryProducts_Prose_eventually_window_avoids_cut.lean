-- Prove2me | solution 1 for UnitaryProducts.Prose.eventually_window_avoids_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:03.989866+00:00
-- url     : https://prove2.me/submissions/1ee2773a-bc27-42ba-b6f7-b1fab5fac5f5

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_e0.hex_7d.Thm_UnitaryProducts_Prose_eventually_window_in_principal_turn
public import Theorems.hex_29.hex_6a.Thm_UnitaryProducts_Prose_exp_neg_I_mem_slitPlane

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {a : ℝ → ℝ} {s₀ θ : ℝ} {S : Set ℝ}
    (ha : ContinuousWithinAt a S s₀) (hθ : 0 < θ) :
    ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < θ / 2 ∧
      ∀ x ∈ Icc (a s) (a s + (2 * π - θ)),
        x - (a s₀ + (2 * π - θ) / 2) ∈ Ioo (-π) π ∧
        Complex.exp (-I * ((x - (a s₀ + (2 * π - θ) / 2) : ℝ) : ℂ)) ∈
          Complex.slitPlane := by
  filter_upwards [eventually_window_in_principal_turn ha hθ] with s hs
  exact ⟨hs.1, fun x hx ↦ ⟨hs.2 x hx, exp_neg_I_mem_slitPlane (hs.2 x hx)⟩⟩
end UnitaryProducts.Prose
