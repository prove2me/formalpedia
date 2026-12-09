-- Prove2me | solution 1 for GlobalTheory.T.fourierJacobi_constant_term_eq_zero_of_flow_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:09.767375+00:00
-- url     : https://prove2.me/submissions/bf9d327d-c9e4-47b4-b9d1-70075d35a24d

import Mathlib
import Definitions.hex_3e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourierJacobiConstantTermEqZeroOfFlowLine
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_d4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourierJacobiConstantTermEqZeroOfFlowLineStatement
import Theorems.hex_e0.hex_ed.Thm_GlobalTheory_CuspLimit_fj_zero_eq_zero_of_line
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (ξ : Fin r → E) (x : Frame X.Ψ r) (s : X.Ψ → ℂ) (d : X.Ψ → ℝ) (T : ℝ) (g : ℤ → ℂ), X.IsSec la P → FreqNonneg X la P → X.IsIso ξ → x ∈ X.dom → (∀ τ, 0 < d τ) → (∀ m ≤ 0, g m = 0) → (∀ w : ℂ, T < w.im → X.flow ξ (fun τ => s τ + w * (d τ : ℂ)) x ∈ X.dom ∧ HasSum (fun m : ℤ => g m * ReciprocityTheory.ChartRestriction.G.Geo.Tor.eTwoPi w ^ m) (P (X.flow ξ (fun τ => s τ + w * (d τ : ℂ)) x))) → X.fj la ξ 0 P x = 0 := by
  first | exact @GlobalTheory.CuspLimit.fj_zero_eq_zero_of_line | exact GlobalTheory.CuspLimit.fj_zero_eq_zero_of_line | (intros; apply GlobalTheory.CuspLimit.fj_zero_eq_zero_of_line <;> assumption)
end _root_.GlobalTheory.T
