-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cusp.modAct_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:37:41.926466+00:00
-- url     : https://prove2.me/submissions/7c7ab632-ee40-4b79-8d87-c8244b400052

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_33.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CongruenceSubgroupOfFormAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {R : Type} [Ring R] {L : Type} [AddCommGroup L] [Module R L]
theorem solution (N : ℕ) (γ : L ≃ₗ[R] L) (a : L) :
    modAct N γ (a : L ⧸ multiplesSub L N) = ((γ a : L) : L ⧸ multiplesSub L N) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
