-- Prove2me | solution 1 for GlobalTheory.T.hermitian_form_positive_log_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:36:02.781678+00:00
-- url     : https://prove2.me/submissions/2dbce680-200b-4512-967c-542dc649a5e3

import Mathlib
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChart
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChartStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_1b.hex_34.Thm_GlobalTheory_hermForm_norm_comparison_of_periods
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n a g r : ℕ) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) (M : Matrix (Fin r) (Fin r) ℝ) (Hm : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ), DifferentiableOn ℂ lam (logDom n a) → (∀ t ∈ logDom n a, LinearIndependent ℝ (lam t) ∧ Submodule.span ℝ (Set.range (lam t)) = ⊤ ∧ (Hm t).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) z z).re) ∧ (∀ i i', (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) (lam t i) (lam t i')).im = M i i') ∧ ∀ i, ∑ m, ρ i m • lam t m = Pi.single i 1) → (∃ (C : ℝ) (k : ℕ), ∀ t ∈ logDom n a, ‖logExp a t‖ ≤ 1 / 2 → (∀ i : Fin n, (i : ℕ) < a → |(t i).im| ≤ Real.pi) → ‖lam t‖ ≤ C * (1 + ‖t‖) ^ k) → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ t ∈ logDom n a, ‖logExp a t‖ ≤ 1 / 2 → (∀ i : Fin n, (i : ℕ) < a → |(t i).im| ≤ Real.pi) → ∀ w : Fin g → ℂ, (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) w w).re ≤ C * (1 + ‖t‖) ^ k * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ C * (1 + ‖t‖) ^ k * (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) w w).re := by
  first | exact @GlobalTheory.hermForm_norm_comparison_of_periods | exact GlobalTheory.hermForm_norm_comparison_of_periods | (intros; apply GlobalTheory.hermForm_norm_comparison_of_periods <;> assumption)
end _root_.GlobalTheory.T
