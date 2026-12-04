-- Prove2me | solution 1 for GlobalTheory.T.isFineModuliAtComplexEmbedding_complexBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:21:31.989368+00:00
-- url     : https://prove2.me/submissions/37cf9fe4-74b5-40d6-ad6b-0405862f14cf

import Mathlib
import Definitions.hex_63.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFineModuliAtComplexEmbeddingComplexBaseChange
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFineModuliAtComplexEmbeddingComplexBaseChangeStatement
import Theorems.hex_ea.hex_66.Thm_GlobalTheory_PELU_fineAt_of_isBC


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
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (R : Type) [CommRing R] (σ : R →+* ℂ) (Λ : Type) (F : Fam R O Λ g) (N : ℕ) (C : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (F' : Fam ℂ O Λ g), IsBC F' F σ → FineAt F σ ρ N C → FineAt F' (RingHom.id ℂ) ρ N C := by
  first | exact @GlobalTheory.PELU.fineAt_of_isBC | exact GlobalTheory.PELU.fineAt_of_isBC | (intros; apply GlobalTheory.PELU.fineAt_of_isBC <;> assumption)
end _root_.GlobalTheory.T
