-- Prove2me | solution 3 for GlobalTheory.RowCut.mem_SB_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:58.23012+00:00
-- url     : https://prove2.me/submissions/4aac897d-4109-4088-b5fe-24d158455dea

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
theorem solution {Z : Type} [TopologicalSpace Z] (f : Z → ℂ) :
    f ∈ GlobalTheory.SplitWeil.SB Z ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold GlobalTheory.SplitWeil.SB; try unfold IsLocallyConstant; try unfold HasCompactSupport; first | tauto | simp_all | grind | aesop)
