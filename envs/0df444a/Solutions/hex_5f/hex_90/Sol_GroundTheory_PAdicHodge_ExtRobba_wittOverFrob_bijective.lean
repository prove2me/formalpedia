-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.wittOverFrob_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:13:43.476374+00:00
-- url     : https://prove2.me/submissions/6adad58e-46d0-41ea-b648-0d989a945417

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma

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
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (a : ℕ) : Function.Bijective (wittOverFrob p ι a) := by
  have hb : Function.Bijective (iterateFrobenius L p a) := by
    rw [← coe_iterateFrobeniusEquiv]; exact (iterateFrobeniusEquiv L p a).bijective
  have hm : Function.Bijective (WittVector.map (iterateFrobenius L p a) : WittVector p L → WittVector p L) :=
    ⟨WittVector.map_injective _ hb.1, WittVector.map_surjective _ hb.2⟩
  exact (WittOver.equiv p ι).symm.bijective.comp (hm.comp (WittOver.equiv p ι).bijective)
end GroundTheory.PAdicHodge.ExtRobba
