-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.enorm_indicator_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:11.517501+00:00
-- url     : https://prove2.me/submissions/5896e79b-eac5-4b8c-b7d9-52ff238e7026

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (x : G) :
    ‖((E.indicator (1 : G → ℝ) x : ℝ) : ℂ)‖ₑ = E.indicator (1 : G → ℝ≥0∞) x := by
  by_cases hx : x ∈ E <;> simp [hx]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
