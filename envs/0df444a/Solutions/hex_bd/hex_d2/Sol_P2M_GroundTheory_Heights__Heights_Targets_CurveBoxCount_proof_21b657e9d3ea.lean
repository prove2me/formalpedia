-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveBoxCount_proof_21b657e9d3ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:49:37.252145+00:00
-- url     : https://prove2.me/submissions/57c2d81e-daa6-4b93-891e-89dc7c922b7a

import Mathlib
import Definitions.hex_ce.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxCount
import Definitions.hex_07.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxSmall
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
import Definitions.hex_ed.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Targets
namespace CurveBoxCount
theorem _root_.solution (hS : CurveBoxSmall.Statement) (hL : CurveBoxLattice.Statement) :
    CurveBoxCount.Statement := by
  intro K _ ι _ Ω _ y A c R hP hB hA hc hR hRu
  obtain ⟨C, hC⟩ := hL K ι Ω y A c R hP hB hA hc hR hRu
  refine ⟨C, fun τ hτ => ?_⟩
  have e : smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) τ =
      Real.log (Nat.card {s : chartLat y A.a τ //
        ∀ σ : Ω →+* ℂ, ‖σ ((s : Ω) / chartUnit y c A.a τ)‖ ≤ chartRadius A c (fun p => σ (y p)) ^ τ}) := by
    unfold smallSectionCount
    rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun s : chartLat y A.a τ => IsSmallH (mCoordIdeal y) y A τ (s : Ω))
      fun s => hS K ι Ω y A c hP hB hc τ (s : Ω))]
  rw [e]
  exact hC τ hτ
end CurveBoxCount
end GroundTheory.Heights₂.Heights.Targets
