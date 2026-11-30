-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:08.450751+00:00
-- url     : https://prove2.me/submissions/a2773f9c-b641-405a-9dea-73b5dee78579

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule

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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable (v : UnitOrd R φ)
namespace GroundTheory.PAdicHodge.PhiModule.UnitOrd
theorem _root_.solution {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    v.ord (hx.mul hy).unit = v.ord hx.unit + v.ord hy.unit := by
  rw [← v.map_mul]; congr 1; ext; simp
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
