-- Prove2me | solution 1 for GlobalTheory.T.ext_trace_wedge_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:36.507843+00:00
-- url     : https://prove2.me/submissions/926b05eb-12c9-48ab-9a43-9d72fb62a29c

import Mathlib
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZero
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZeroStatement
import Theorems.hex_cd.hex_1f.Thm_GlobalTheory_extTrace_wedge_self_eq_zero_of_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsPosFrame U H) (hz : z ∈ U) (hm : Fintype.card m = 1) (hl : Fintype.card l = 1) (ξ₁ η₁ ξ₂ η₂ : V), wedge (extTrace H z) (extTrace H z) ξ₁ η₁ ξ₂ η₂ = 0 := by
  first | exact @GlobalTheory.extTrace_wedge_self_eq_zero_of_line | exact GlobalTheory.extTrace_wedge_self_eq_zero_of_line | (intros; apply GlobalTheory.extTrace_wedge_self_eq_zero_of_line <;> assumption)
end _root_.GlobalTheory.T
