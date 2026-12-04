-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.N_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:30:10.644841+00:00
-- url     : https://prove2.me/submissions/6ab7a947-e8c2-42fe-a08a-068e9bb862f8

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
open GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
variable {Φ : M →ₛₗ[F.phi] M}
namespace GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
theorem _root_.solution (S : SlopeFiltration F Φ) : Monotone S.N := by
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases hi : i < S.length
  · exact (S.lt_succ i hi).le
  · rw [S.N_of_le i (not_lt.1 hi), S.N_of_le (i + 1) (by omega)]
end GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
