-- Prove2me | solution 1 for GlobalTheory.T.exists_affine_equation_holomorphic_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:40.811538+00:00
-- url     : https://prove2.me/submissions/dae74f7d-90c8-4c3c-96ce-33199bd92814

import Mathlib
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimit
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimitStatement
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_01.hex_e1.Thm_GlobalTheory_ShFam_BdArc_mem_H0_and_vanishOn_of_tendsto
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (Y : GlobalTheory.ProjVar.Var F) (Δ bd : Y.Dv) (g : Y.Fn), Y.Eff bd → (∀ y : Y.X, y ∉ Y.supp bd → Δ.RegularAt y g) → (∀ y ∈ Y.supp bd, ∀ V : Y.X.Opens, y ∈ V → ∃ (U : Y.X.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (t : Y.Fnˣ), U ≤ V ∧ (∀ y' ∈ U, Δ.IsEqn y' t) ∧ ∀ (a b : Γ(Y.X, U)) (ψ : ℂ → (Γ(Y.X, U) →+* ℂ)) (r : ℝ), IsHolPts ψ r → (∀ u ∈ Metric.ball (0 : ℂ) r, spMap (ψ u) ≫ (show Sp Γ(Y.X, U) ⟶ Y.X from hU.fromSpec) ≫ Y.str = spMap σ) → (∀ s, (spMap (ψ 0) ≫ (show Sp Γ(Y.X, U) ⟶ Y.X from hU.fromSpec)) s ∈ Y.supp bd) → (∀ u ∈ Metric.ball (0 : ℂ) r, u ≠ 0 → ∀ s, (spMap (ψ u) ≫ (show Sp Γ(Y.X, U) ⟶ Y.X from hU.fromSpec)) s ∉ Y.supp bd) → fnOf U (gen_mem hy) a = g * t * fnOf U (gen_mem hy) b → (∀ u ∈ Metric.ball (0 : ℂ) r, u ≠ 0 → ψ u b ≠ 0) → Tendsto (fun u => ψ u a / ψ u b) (𝓝[≠] 0) (𝓝 0)) → g ∈ Y.H0 Δ ∧ Y.vanishOn Δ g (Y.supp bd) := by
  first | exact @GlobalTheory.ShFam.BdArc.mem_H0_and_vanishOn_of_tendsto | exact GlobalTheory.ShFam.BdArc.mem_H0_and_vanishOn_of_tendsto | (intros; apply GlobalTheory.ShFam.BdArc.mem_H0_and_vanishOn_of_tendsto <;> assumption)
end _root_.GlobalTheory.T
