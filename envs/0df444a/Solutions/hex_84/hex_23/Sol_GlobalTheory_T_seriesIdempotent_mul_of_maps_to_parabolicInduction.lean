-- Prove2me | solution 1 for GlobalTheory.T.seriesIdempotent_mul_of_maps_to_parabolicInduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:33.725218+00:00
-- url     : https://prove2.me/submissions/15b261dd-a32d-4fb6-9a8b-14c32a693286

import Mathlib
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_db.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInductionStatement
import Theorems.hex_24.hex_83.Thm_GlobalTheory_SerSys_Prod_series_of_mapsToProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (S : Sys g) (n a b : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W) (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W'), IsIrrRep π → MapsToProd π σ ρ → ∀ F, Has S π F → ∃ f f', Has S σ f ∧ Has S ρ f' ∧ F = f * f' := by
  first | exact @GlobalTheory.SerSys.Prod.series_of_mapsToProd | exact GlobalTheory.SerSys.Prod.series_of_mapsToProd | (intros; apply GlobalTheory.SerSys.Prod.series_of_mapsToProd <;> assumption)
end _root_.GlobalTheory.T
