-- Prove2me | solution 1 for SeveralComplexVariables.coeff_holomorphicTaylorSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:06.277885+00:00
-- url     : https://prove2.me/submissions/1c3ca385-fb11-4910-8057-b6ff8abddd07

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_2f.hex_a5.Thm_SeveralComplexVariables_polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → ℂ} {c : Fin d → ℂ}
    {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (holomorphicTaylorSeries f c) = polydiscCauchyCoeffWithRadii f c R m := by
  exact (polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv hR hfc hfa m).symm
end SeveralComplexVariables
