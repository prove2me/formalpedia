-- Prove2me | solution 1 for GlobalTheory.T.almostLowerTriangular_diag_minor_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:17:29.644935+00:00
-- url     : https://prove2.me/submissions/1a5d7eda-2ef3-4f9e-9aa3-58d92d365ae6

import Mathlib
import Definitions.hex_32.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnit
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnitStatement
import Theorems.hex_d4.hex_52.Thm_GlobalTheory_FlagPush_almostLow_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) (m : ι → ℕ) (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ (K : Type) [Field K] (O : Subring K) (g : Mat m K), AlmostLow τ a b g → Par 0 O g → (∀ x : Root m, x ≠ ⟨τ, a⟩ → x ≠ ⟨τ, b⟩ → g x.1 x.2 x.2 ≠ 0 ∧ (g x.1 x.2 x.2)⁻¹ ∈ O) ∧ minor τ a b g ≠ 0 ∧ (minor τ a b g)⁻¹ ∈ O := by
  first | exact @GlobalTheory.FlagPush.almostLow_units | exact GlobalTheory.FlagPush.almostLow_units | (intros; apply GlobalTheory.FlagPush.almostLow_units <;> assumption)
end _root_.GlobalTheory.T
