-- Prove2me | solution 1 for GlobalTheory.T.complexUniformisation_of_complexBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:17:20.299608+00:00
-- url     : https://prove2.me/submissions/7dea7a7e-c50f-444f-8cf6-e3037476080e

import Mathlib
import Definitions.hex_6e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfComplexBaseChange
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_4b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfComplexBaseChangeStatement
import Theorems.hex_bf.hex_eb.Thm_GlobalTheory_PELU_unif_of_isBC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (R : Type) [CommRing R] (σ : R →+* ℂ) (Λ : Type) (F : Fam R O Λ g) (N : ℕ) (C : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (F' : Fam ℂ O Λ g), IsBC F' F σ → Nonempty (Unif F' (RingHom.id ℂ) ρ N C) → Nonempty (Unif F σ ρ N C) := by
  first | exact @GlobalTheory.PELU.unif_of_isBC | exact GlobalTheory.PELU.unif_of_isBC | (intros; apply GlobalTheory.PELU.unif_of_isBC <;> assumption)
end _root_.GlobalTheory.T
