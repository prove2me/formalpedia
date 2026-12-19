-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_intEval_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:19.594928+00:00
-- url     : https://prove2.me/submissions/570c39bb-a4af-42b3-80fe-ff7c83082f5a

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ξ : T.int} (hξ : T.IsPrimOne ξ) (X : T.int) : ‖T.intEval hξ X‖ ≤ 1 := by
  rw [intEval, RingHom.comp_apply, norm_toUntiltField]; exact T.untiltNorm_le_one hξ _
end GroundTheory.PAdicHodge.TeichLift
