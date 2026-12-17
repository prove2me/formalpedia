-- Prove2me | solution 1 for GlobalTheory.T.complexUniformisation_of_markedPeriods_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:10:53.739033+00:00
-- url     : https://prove2.me/submissions/5489ca0e-5a8a-4a38-aed3-0207e2382612

import Mathlib
import Definitions.hex_40.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfMarkedPeriodsFamily
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfMarkedPeriodsFamilyStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_28.hex_c2.Thm_GlobalTheory_PELU_unif_of_fineAt
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (Λ : Type) (F : Fam ℂ O Λ g) (N : ℕ) (C : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (d : ℕ), 3 ≤ N → (∀ a, F.eta a ^ N = 1) → SmoothOfRelativeDimension d F.s → QuasiCompact F.s → (∀ D' t, C D' t → FullMark N D' t) → FineAt F (RingHom.id ℂ) ρ N C → Nonempty (Unif F (RingHom.id ℂ) ρ N C) := by
  first | exact @GlobalTheory.PELU.unif_of_fineAt | exact GlobalTheory.PELU.unif_of_fineAt | (intros; apply GlobalTheory.PELU.unif_of_fineAt <;> assumption)
end _root_.GlobalTheory.T
