-- Prove2me | solution 1 for GlobalTheory.T.lintegral_two_step_unfolding_semidirect_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:38:50.825759+00:00
-- url     : https://prove2.me/submissions/b9089b28-9afb-4d8e-812c-5dccd5d6c226

import Mathlib
import Definitions.hex_57.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTwoStepUnfoldingSemidirectLattice
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTwoStepUnfoldingSemidirectLatticeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_57.hex_00.Thm_GlobalTheory_ResLine_lintegral_two_step_unfolding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N M Λ : Subgroup G) [Countable Λ] (ν : Measure N) (π : Measure M) (DN : Set N) (DM : Set M), SemiLat N M Λ ν π DN DM → ∀ (μ : Measure G) (D : Set G), μ.IsHaarMeasure → IsFundamentalDomain Λ D μ → ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ x in D, ∫⁻ m : M, ∫⁻ u : N, φ (u * m * x) ∂ν ∂π ∂μ = ν DN * π DM * ∫⁻ x, φ x ∂μ := by
  first | exact @GlobalTheory.ResLine.lintegral_two_step_unfolding | exact GlobalTheory.ResLine.lintegral_two_step_unfolding | (intros; apply GlobalTheory.ResLine.lintegral_two_step_unfolding <;> assumption)
end _root_.GlobalTheory.T
