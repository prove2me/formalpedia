-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSmooth_parabolicInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:12:23.361812+00:00
-- url     : https://prove2.me/submissions/efc75f12-b9ac-4ff3-9431-48195587a13c

import Mathlib
import Definitions.hex_9f.hex_ce.Def_GroundTheory_AutomorphicForms_Induction
import Definitions.hex_b5.hex_eb.Def_GroundTheory_AutomorphicForms_InductionJacquet
import Definitions.hex_49.hex_88.Def_GroundTheory_AutomorphicForms_InductionParabolicLocal
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Theorems.hex_f9.hex_00.Thm_GroundTheory_Automorphic_isSmooth_indRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology Filter Set MeasureTheory Measure
open scoped NNReal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (σ : Representation ℂ (levi F n β) W) :
    IsSmooth (parabolicInd F n β σ) :=
  isSmooth_indRep _ _
end GroundTheory.Automorphic.Parabolic
